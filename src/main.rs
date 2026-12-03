//! Standalone read-only certifier for `nash-22n-quadratic`:
//! 1. Independently enumerates all 135 non-empty support profiles of the explicit `2 × 2 × 4`
//!    integer game `G29` (`max |entry| = 39`), verifying all 29 strictly regular Nash equilibria
//!    and exact Shapley index sum `+1` (`15` positive, `14` negative).
//! 2. Independently verifies across all `24^4 × 2^16 = 21,743,271,936` generic `2 × 2 × 4`
//!    sign patterns (modulo `S_4 × D_4` orbit reduction) that `tot ≤ 33` (odd), and cross-checks
//!    that `G29`'s own sign pattern receives upper bound `≥ 29`.
//! 3. Verifies the explicit 4-bilinear-surface sharpness witness on `(0, 1)^2` realizing all `7`
//!    strictly active triple-indifference points allowed by the Hyperbolic-Paraboloid Ray Theorem.

use std::collections::{HashMap, HashSet};
use std::time::Instant;

// ============================================================================
// Part 1: Explicit 2x2x4 Witness G29 (max |entry| = 39)
// ============================================================================

const D0: [[f64; 4]; 2] = [
    [24.0, -10.0, 3.0, -28.0],
    [-28.0, 30.0, -11.0, 34.0],
];

const D1: [[f64; 4]; 2] = [
    [-1.0, 2.0, 13.0, -39.0],
    [29.0, -1.0, -22.0, 2.0],
];

const U2: [[[f64; 4]; 2]; 2] = [
    [[0.0, 17.0, 12.0, 20.0], [0.0, -38.0, -14.0, -32.0]],
    [[0.0, -5.0, 2.0, -16.0], [0.0, 10.0, -19.0, 29.0]],
];

#[derive(Clone, Debug)]
struct Eq224 {
    kind: &'static str,
    x: f64,
    y: f64,
    z: [f64; 4],
    idx: i32,
    min_slack: f64,
}

fn eval_d0(y: f64, z: &[f64; 4]) -> f64 {
    (0..4)
        .map(|k| ((1.0 - y) * D0[0][k] + y * D0[1][k]) * z[k])
        .sum()
}

fn eval_d1(x: f64, z: &[f64; 4]) -> f64 {
    (0..4)
        .map(|k| ((1.0 - x) * D1[0][k] + x * D1[1][k]) * z[k])
        .sum()
}

fn eval_u2(x: f64, y: f64, k: usize) -> f64 {
    (1.0 - x) * (1.0 - y) * U2[0][0][k]
        + x * (1.0 - y) * U2[1][0][k]
        + (1.0 - x) * y * U2[0][1][k]
        + x * y * U2[1][1][k]
}

fn u2_dx(y: f64, k: usize) -> f64 {
    (1.0 - y) * (U2[1][0][k] - U2[0][0][k]) + y * (U2[1][1][k] - U2[0][1][k])
}

fn u2_dy(x: f64, k: usize) -> f64 {
    (1.0 - x) * (U2[0][1][k] - U2[0][0][k]) + x * (U2[1][1][k] - U2[1][0][k])
}

fn support_neg_jac_det(s0: &[usize], s1: &[usize], s2: &[usize], x: f64, y: f64, z: &[f64; 4]) -> f64 {
    let d0_dy: f64 = (0..4).map(|k| (D0[1][k] - D0[0][k]) * z[k]).sum();
    let d1_dx: f64 = (0..4).map(|k| (D1[1][k] - D1[0][k]) * z[k]).sum();
    let d0_k = |k: usize| (1.0 - y) * D0[0][k] + y * D0[1][k];
    let d1_k = |k: usize| (1.0 - x) * D1[0][k] + x * D1[1][k];
    match (s0.len(), s1.len(), s2.len()) {
        (1, 1, 1) => 1.0,
        (2, 2, 1) => (-d0_dy) * d1_dx,
        (1, 2, 2) => {
            let (k1, k2) = (s2[0], s2[1]);
            (-(d1_k(k2) - d1_k(k1))) * (u2_dy(x, k2) - u2_dy(x, k1))
        }
        (2, 1, 2) => {
            let (k1, k2) = (s2[0], s2[1]);
            (-(d0_k(k2) - d0_k(k1))) * (u2_dx(y, k2) - u2_dx(y, k1))
        }
        (2, 2, 2) => {
            let (k1, k2) = (s2[0], s2[1]);
            let a = d0_dy;
            let b = d0_k(k2) - d0_k(k1);
            let c = d1_dx;
            let d = d1_k(k2) - d1_k(k1);
            let e = u2_dx(y, k2) - u2_dx(y, k1);
            let f = u2_dy(x, k2) - u2_dy(x, k1);
            -(a * d * e + b * c * f)
        }
        (2, 2, 3) => {
            let (k1, k2, k3) = (s2[0], s2[1], s2[2]);
            let m00 = d0_k(k2) - d0_k(k1);
            let m01 = d0_k(k3) - d0_k(k1);
            let m10 = d1_k(k2) - d1_k(k1);
            let m11 = d1_k(k3) - d1_k(k1);
            let j00 = u2_dx(y, k2) - u2_dx(y, k1);
            let j01 = u2_dy(x, k2) - u2_dy(x, k1);
            let j10 = u2_dx(y, k3) - u2_dx(y, k1);
            let j11 = u2_dy(x, k3) - u2_dy(x, k1);
            (m00 * m11 - m01 * m10) * (j00 * j11 - j01 * j10)
        }
        _ => 0.0,
    }
}

fn solve_quad(a: f64, b: f64, c: f64) -> Vec<f64> {
    if a.abs() < 1e-14 {
        if b.abs() < 1e-14 {
            return vec![];
        }
        return vec![-c / b];
    }
    let disc = b * b - 4.0 * a * c;
    if disc < 0.0 {
        return vec![];
    }
    let sd = disc.sqrt();
    if sd < 1e-14 {
        vec![-b / (2.0 * a)]
    } else {
        vec![(-b - sd) / (2.0 * a), (-b + sd) / (2.0 * a)]
    }
}

fn check_candidate(
    kind: &'static str,
    s0: &[usize],
    s1: &[usize],
    s2: &[usize],
    x: f64,
    y: f64,
    z: [f64; 4],
) -> Option<Eq224> {
    let eps = 1e-11;
    let tol = 1e-9;
    // Check strict interior of support
    if s0.len() == 2 && !(x > eps && x < 1.0 - eps) {
        return None;
    }
    if s1.len() == 2 && !(y > eps && y < 1.0 - eps) {
        return None;
    }
    for &k in s2 {
        if z[k] <= eps {
            return None;
        }
    }
    if (z.iter().sum::<f64>() - 1.0).abs() > tol {
        return None;
    }

    let mut min_slack = f64::INFINITY;
    let d0v = eval_d0(y, &z);
    if s0.len() == 2 {
        if d0v.abs() > tol {
            return None;
        }
    } else if s0[0] == 0 {
        if d0v >= -eps {
            return None;
        }
        min_slack = min_slack.min(-d0v);
    } else {
        if d0v <= eps {
            return None;
        }
        min_slack = min_slack.min(d0v);
    }

    let d1v = eval_d1(x, &z);
    if s1.len() == 2 {
        if d1v.abs() > tol {
            return None;
        }
    } else if s1[0] == 0 {
        if d1v >= -eps {
            return None;
        }
        min_slack = min_slack.min(-d1v);
    } else {
        if d1v <= eps {
            return None;
        }
        min_slack = min_slack.min(d1v);
    }

    let u2v: [f64; 4] = [
        eval_u2(x, y, 0),
        eval_u2(x, y, 1),
        eval_u2(x, y, 2),
        eval_u2(x, y, 3),
    ];
    let p2: f64 = (0..4).map(|k| z[k] * u2v[k]).sum();
    for k in 0..4 {
        if s2.contains(&k) {
            if (u2v[k] - p2).abs() > tol {
                return None;
            }
        } else {
            let sl = p2 - u2v[k];
            if sl <= eps {
                return None;
            }
            min_slack = min_slack.min(sl);
        }
    }

    let det = support_neg_jac_det(s0, s1, s2, x, y, &z);
    assert!(det.abs() > 1e-9, "Singular Jacobian encountered!");
    let idx = if det > 0.0 { 1 } else { -1 };

    Some(Eq224 {
        kind,
        x,
        y,
        z,
        idx,
        min_slack,
    })
}

fn verify_g29() {
    let mut eqs: Vec<Eq224> = Vec::new();
    let s0_all: [&[usize]; 3] = [&[0], &[1], &[0, 1]];
    let s1_all: [&[usize]; 3] = [&[0], &[1], &[0, 1]];
    let mut s2_all: Vec<Vec<usize>> = Vec::new();
    for m in 1..16usize {
        let v: Vec<usize> = (0..4).filter(|&k| ((m >> k) & 1) == 1).collect();
        s2_all.push(v);
    }
    assert_eq!(s0_all.len() * s1_all.len() * s2_all.len(), 135);

    for &s0 in &s0_all {
        for &s1 in &s1_all {
            for s2 in &s2_all {
                match (s0.len(), s1.len(), s2.len()) {
                    (1, 1, 1) => {
                        let x = s0[0] as f64;
                        let y = s1[0] as f64;
                        let mut z = [0.0; 4];
                        z[s2[0]] = 1.0;
                        if let Some(eq) = check_candidate("(1,1,1)", s0, s1, s2, x, y, z) {
                            eqs.push(eq);
                        }
                    }
                    (2, 2, 1) => {
                        let k = s2[0];
                        let dy = D0[1][k] - D0[0][k];
                        let dx = D1[1][k] - D1[0][k];
                        if dy.abs() > 1e-12 && dx.abs() > 1e-12 {
                            let y = -D0[0][k] / dy;
                            let x = -D1[0][k] / dx;
                            let mut z = [0.0; 4];
                            z[k] = 1.0;
                            if let Some(eq) = check_candidate("(2,2,1)", s0, s1, s2, x, y, z) {
                                eqs.push(eq);
                            }
                        }
                    }
                    (1, 2, 2) => {
                        let i = s0[0];
                        let x = i as f64;
                        let (k1, k2) = (s2[0], s2[1]);
                        let a0 = U2[i][0][k2] - U2[i][0][k1];
                        let a1 = U2[i][1][k2] - U2[i][1][k1];
                        let denom_y = a1 - a0;
                        let denom_z = D1[i][k2] - D1[i][k1];
                        if denom_y.abs() > 1e-12 && denom_z.abs() > 1e-12 {
                            let y = -a0 / denom_y;
                            let w = -D1[i][k1] / denom_z;
                            let mut z = [0.0; 4];
                            z[k1] = 1.0 - w;
                            z[k2] = w;
                            if let Some(eq) = check_candidate("(1,2,2)", s0, s1, s2, x, y, z) {
                                eqs.push(eq);
                            }
                        }
                    }
                    (2, 1, 2) => {
                        let j = s1[0];
                        let y = j as f64;
                        let (k1, k2) = (s2[0], s2[1]);
                        let a0 = U2[0][j][k2] - U2[0][j][k1];
                        let a1 = U2[1][j][k2] - U2[1][j][k1];
                        let denom_x = a1 - a0;
                        let denom_z = D0[j][k2] - D0[j][k1];
                        if denom_x.abs() > 1e-12 && denom_z.abs() > 1e-12 {
                            let x = -a0 / denom_x;
                            let w = -D0[j][k1] / denom_z;
                            let mut z = [0.0; 4];
                            z[k1] = 1.0 - w;
                            z[k2] = w;
                            if let Some(eq) = check_candidate("(2,1,2)", s0, s1, s2, x, y, z) {
                                eqs.push(eq);
                            }
                        }
                    }
                    (2, 2, 2) => {
                        // Parameterize by w = z[k2] in (0, 1):
                        // d0(y, w) = 0 => y = -(D0[0][k1]*(1-w) + D0[0][k2]*w) / ((D0[1][k1]-D0[0][k1])*(1-w) + (D0[1][k2]-D0[0][k2])*w)
                        // d1(x, w) = 0 => x = -(D1[0][k1]*(1-w) + D1[0][k2]*w) / ((D1[1][k1]-D1[0][k1])*(1-w) + (D1[1][k2]-D1[0][k2])*w)
                        // Substitute into bilinear diff (u2(k2) - u2(k1)) = 0 => quadratic in w!
                        let (k1, k2) = (s2[0], s2[1]);
                        let yn0 = -D0[0][k1];
                        let yn1 = -(D0[0][k2] - D0[0][k1]);
                        let yd0 = D0[1][k1] - D0[0][k1];
                        let yd1 = (D0[1][k2] - D0[0][k2]) - yd0;

                        let xn0 = -D1[0][k1];
                        let xn1 = -(D1[0][k2] - D1[0][k1]);
                        let xd0 = D1[1][k1] - D1[0][k1];
                        let xd1 = (D1[1][k2] - D1[0][k2]) - xd0;

                        // Clear denominators: u2(k2)-u2(k1) = c00*(1-x)*(1-y) + c10*x*(1-y) + c01*(1-x)*y + c11*x*y
                        let c00 = U2[0][0][k2] - U2[0][0][k1];
                        let c10 = U2[1][0][k2] - U2[1][0][k1];
                        let c01 = U2[0][1][k2] - U2[0][1][k1];
                        let c11 = U2[1][1][k2] - U2[1][1][k1];
                        // Multiply by xd(w)*yd(w):
                        // (xd - xn)*(yd - yn)*c00 + xn*(yd - yn)*c10 + (xd - xn)*yn*c01 + xn*yn*c11 = 0
                        let mul_lin = |p0: f64, p1: f64, q0: f64, q1: f64| -> (f64, f64, f64) {
                            (p1 * q1, p0 * q1 + p1 * q0, p0 * q0)
                        };
                        let t00 = mul_lin(xd0 - xn0, xd1 - xn1, yd0 - yn0, yd1 - yn1);
                        let t10 = mul_lin(xn0, xn1, yd0 - yn0, yd1 - yn1);
                        let t01 = mul_lin(xd0 - xn0, xd1 - xn1, yn0, yn1);
                        let t11 = mul_lin(xn0, xn1, yn0, yn1);
                        let qa = c00 * t00.0 + c10 * t10.0 + c01 * t01.0 + c11 * t11.0;
                        let qb = c00 * t00.1 + c10 * t10.1 + c01 * t01.1 + c11 * t11.1;
                        let qc = c00 * t00.2 + c10 * t10.2 + c01 * t01.2 + c11 * t11.2;
                        for w in solve_quad(qa, qb, qc) {
                            let xd = xd0 + xd1 * w;
                            let yd = yd0 + yd1 * w;
                            if xd.abs() > 1e-12 && yd.abs() > 1e-12 {
                                let x = (xn0 + xn1 * w) / xd;
                                let y = (yn0 + yn1 * w) / yd;
                                let mut z = [0.0; 4];
                                z[k1] = 1.0 - w;
                                z[k2] = w;
                                if let Some(eq) = check_candidate("(2,2,2)", s0, s1, s2, x, y, z) {
                                    eqs.push(eq);
                                }
                            }
                        }
                    }
                    (2, 2, 3) => {
                        // Two bilinear equations u2(k2)-u2(k1) = 0 and u2(k3)-u2(k1) = 0 in (x, y)
                        let (k1, k2, k3) = (s2[0], s2[1], s2[2]);
                        let bil = |ka: usize, kb: usize| -> (f64, f64, f64, f64) {
                            let v00 = U2[0][0][kb] - U2[0][0][ka];
                            let v10 = U2[1][0][kb] - U2[1][0][ka];
                            let v01 = U2[0][1][kb] - U2[0][1][ka];
                            let v11 = U2[1][1][kb] - U2[1][1][ka];
                            // c0 + cx*x + cy*y + cxy*x*y
                            (v00, v10 - v00, v01 - v00, v11 - v10 - v01 + v00)
                        };
                        let (a0, ax, ay, axy) = bil(k1, k2);
                        let (b0, bx, by, bxy) = bil(k1, k3);
                        // Eliminate y: (a0 + ax*x)*(by + bxy*x) - (b0 + bx*x)*(ay + axy*x) = 0
                        let qa = ax * bxy - bx * axy;
                        let qb = a0 * bxy + ax * by - b0 * axy - bx * ay;
                        let qc = a0 * by - b0 * ay;
                        for x in solve_quad(qa, qb, qc) {
                            let den1 = ay + axy * x;
                            let den2 = by + bxy * x;
                            let y = if den1.abs() >= den2.abs() {
                                if den1.abs() < 1e-12 { continue; }
                                -(a0 + ax * x) / den1
                            } else {
                                if den2.abs() < 1e-12 { continue; }
                                -(b0 + bx * x) / den2
                            };
                            // Solve 3x3 linear system for (z[k1], z[k2], z[k3]):
                            // sum z = 1, d0(y, z) = 0, d1(x, z) = 0
                            let r0 = |k: usize| (1.0 - y) * D0[0][k] + y * D0[1][k];
                            let r1 = |k: usize| (1.0 - x) * D1[0][k] + x * D1[1][k];
                            let m00 = r0(k2) - r0(k1);
                            let m01 = r0(k3) - r0(k1);
                            let m10 = r1(k2) - r1(k1);
                            let m11 = r1(k3) - r1(k1);
                            let det = m00 * m11 - m01 * m10;
                            if det.abs() > 1e-12 {
                                let zk2 = (-r0(k1) * m11 + r1(k1) * m01) / det;
                                let zk3 = (-m00 * r1(k1) + m10 * r0(k1)) / det;
                                let zk1 = 1.0 - zk2 - zk3;
                                let mut z = [0.0; 4];
                                z[k1] = zk1;
                                z[k2] = zk2;
                                z[k3] = zk3;
                                if let Some(eq) = check_candidate("(2,2,3)", s0, s1, s2, x, y, z) {
                                    eqs.push(eq);
                                }
                            }
                        }
                    }
                    _ => {} // Overdetermined in generic 2x2x4 (e.g. |s0|+|s1|+|s2| != ...)
                }
            }
        }
    }

    let mut counts: HashMap<&str, usize> = HashMap::new();
    let mut idx_sum = 0i32;
    let mut pos = 0usize;
    let mut neg = 0usize;
    let mut min_slack = f64::INFINITY;
    for eq in &eqs {
        *counts.entry(eq.kind).or_insert(0) += 1;
        idx_sum += eq.idx;
        if eq.idx > 0 { pos += 1; } else { neg += 1; }
        min_slack = min_slack.min(eq.min_slack);
    }
    let mut min_sep = f64::INFINITY;
    for i in 0..eqs.len() {
        for j in (i + 1)..eqs.len() {
            let mut d = (eqs[i].x - eqs[j].x).abs().max((eqs[i].y - eqs[j].y).abs());
            for k in 0..4 {
                d = d.max((eqs[i].z[k] - eqs[j].z[k]).abs());
            }
            min_sep = min_sep.min(d);
        }
    }
    assert_eq!(eqs.len(), 29, "Expected 29 equilibria!");
    assert_eq!(idx_sum, 1, "Shapley index sum must equal +1!");
    assert_eq!(pos, 15);
    assert_eq!(neg, 14);
    assert!(min_sep > 1e-3);
    println!(
        "[PASS] Check 1 (G29): 29 strictly regular Nash equilibria verified across all 135 supports!"
    );
    println!(
        "       Breakdown: (1,1,1)={}, (2,2,1)={}, (1,2,2)={}, (2,1,2)={}, (2,2,2)={}, (2,2,3)={}",
        counts.get("(1,1,1)").unwrap_or(&0),
        counts.get("(2,2,1)").unwrap_or(&0),
        counts.get("(1,2,2)").unwrap_or(&0),
        counts.get("(2,1,2)").unwrap_or(&0),
        counts.get("(2,2,2)").unwrap_or(&0),
        counts.get("(2,2,3)").unwrap_or(&0),
    );
    println!(
        "       Shapley index sum = +{} ({} pos, {} neg), min slack = {:.6}, min L_inf sep = {:.6}",
        idx_sum, pos, neg, min_slack, min_sep
    );
}

// ============================================================================
// Part 2: Exhaustive 2x2x4 Sign-Pattern Upper Bound (21,743,271,936 patterns)
// ============================================================================

const PAIRS4: [(usize, usize); 6] = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)];

fn gen_perms4() -> [[u8; 4]; 24] {
    let mut out = [[0u8; 4]; 24];
    let mut idx = 0;
    for a in 0..4u8 {
        for b in 0..4u8 {
            if b == a { continue; }
            for c in 0..4u8 {
                if c == a || c == b { continue; }
                out[idx] = [a, b, c, 6 - a - b - c];
                idx += 1;
            }
        }
    }
    out
}

fn pair4_idx(u: usize, v: usize) -> usize {
    let (a, b) = if u < v { (u, v) } else { (v, u) };
    match (a, b) {
        (0, 1) => 0, (0, 2) => 1, (0, 3) => 2,
        (1, 2) => 3, (1, 3) => 4, _ => 5,
    }
}

fn sign_at3(bits: usize, pl: usize, a0: usize, a1: usize, a2: usize) -> bool {
    let (o0, o1) = match pl { 0 => (a1, a2), 1 => (a0, a2), _ => (a0, a1) };
    ((bits >> (pl * 4 + 2 * o0 + o1)) & 1) == 1
}

fn precompute_q3() -> ([u8; 4096], [u8; 4096]) {
    let mut max_c3 = [0u8; 4096];
    let mut max_np = [0u8; 4096];
    for bits in 0..4096 {
        let any_const = ((bits & 0xF) == 0) || ((bits & 0xF) == 0xF)
            || (((bits >> 4) & 0xF) == 0) || (((bits >> 4) & 0xF) == 0xF)
            || (((bits >> 8) & 0xF) == 0) || (((bits >> 8) & 0xF) == 0xF);
        let mut c0 = 0i32;
        for a0 in 0..2 {
            for a1 in 0..2 {
                for a2 in 0..2 {
                    if sign_at3(bits, 0, a0, a1, a2) == (a0 == 1)
                        && sign_at3(bits, 1, a0, a1, a2) == (a1 == 1)
                        && sign_at3(bits, 2, a0, a1, a2) == (a2 == 1)
                    {
                        c0 += 1;
                    }
                }
            }
        }
        let cls = |si0: bool, si1: bool, sj0: bool, sj1: bool| -> i32 {
            if si0 != si1 && sj0 != sj1 {
                if si1 != sj1 { 1 } else { -1 }
            } else {
                0
            }
        };
        let mut f_idx = [0i32; 6];
        let mut f_forced = [false; 6];
        let mut f_blocked = [false; 6];
        for (fi, &(fp, fv)) in [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1)].iter().enumerate() {
            let idx = match fp {
                0 => cls(sign_at3(bits, 1, fv, 0, 0), sign_at3(bits, 1, fv, 0, 1),
                         sign_at3(bits, 2, fv, 0, 0), sign_at3(bits, 2, fv, 1, 0)),
                1 => cls(sign_at3(bits, 0, 0, fv, 0), sign_at3(bits, 0, 0, fv, 1),
                         sign_at3(bits, 2, 0, fv, 0), sign_at3(bits, 2, 1, fv, 0)),
                _ => cls(sign_at3(bits, 0, 0, 0, fv), sign_at3(bits, 0, 0, 1, fv),
                         sign_at3(bits, 1, 0, 0, fv), sign_at3(bits, 1, 1, 0, fv)),
            };
            f_idx[fi] = idx;
            if idx != 0 {
                let fp_bits = (bits >> (fp * 4)) & 0xF;
                let want = fv == 1;
                if fp_bits == 0xF {
                    if want { f_forced[fi] = true; } else { f_blocked[fi] = true; }
                } else if fp_bits == 0x0 {
                    if !want { f_forced[fi] = true; } else { f_blocked[fi] = true; }
                }
            }
        }
        let mut mc3 = 0u8;
        let mut mnp = 0u8;
        for mask in 0..64usize {
            let mut ok = true;
            let mut c2 = 0i32;
            let mut idx_b = c0;
            for fi in 0..6 {
                let on = ((mask >> fi) & 1) == 1;
                if f_idx[fi] == 0 {
                    if on { ok = false; break; }
                } else {
                    if f_forced[fi] && !on { ok = false; break; }
                    if f_blocked[fi] && on { ok = false; break; }
                    if on { c2 += 1; idx_b += f_idx[fi]; }
                }
            }
            if !ok { continue; }
            let delta = 1 - idx_b;
            let opts: &[u8] = if any_const {
                if delta == 0 { &[0] } else { &[] }
            } else if delta == 0 {
                &[0, 2]
            } else if delta.abs() == 1 {
                &[1]
            } else {
                &[]
            };
            for &c3 in opts {
                if c3 > mc3 { mc3 = c3; }
                if (c2 as u8) + c3 > mnp { mnp = (c2 as u8) + c3; }
            }
        }
        max_c3[bits] = mc3;
        max_np[bits] = mnp;
    }
    (max_c3, max_np)
}

fn edge_envelope_masks4(rank_a: &[u8; 4], rank_b: &[u8; 4], top_a: usize, top_b: usize) -> Vec<u8> {
    if top_a == top_b { return vec![0]; }
    let mut masks = Vec::new();
    fn dfs(cur: usize, top_b: usize, mask: u8, ra: &[u8; 4], rb: &[u8; 4], masks: &mut Vec<u8>) {
        if cur == top_b { masks.push(mask); return; }
        for nxt in 0..4 {
            if ra[nxt] > ra[cur] && rb[nxt] < rb[cur] {
                dfs(nxt, top_b, mask | (1u8 << pair4_idx(cur, nxt)), ra, rb, masks);
            }
        }
    }
    dfs(top_a, top_b, 0, rank_a, rank_b, &mut masks);
    masks
}

fn verify_upper_bound_224() {
    let t0 = Instant::now();
    let perms4 = gen_perms4();
    let mut ranks4 = [[0u8; 4]; 24];
    for p in 0..24 {
        for pos in 0..4 {
            ranks4[p][perms4[p][pos] as usize] = pos as u8;
        }
    }
    let (q3_c3, q3_np) = precompute_q3();

    let mut perm4_to_id = HashMap::new();
    for (id, &p) in perms4.iter().enumerate() {
        perm4_to_id.insert(p, id);
    }
    let mut relabel_p = [[0u8; 24]; 24];
    let mut inv_p = [0usize; 24];
    for s in 0..24 {
        let mut iv = [0u8; 4];
        for k in 0..4 { iv[perms4[s][k] as usize] = k as u8; }
        inv_p[s] = *perm4_to_id.get(&iv).unwrap();
        for p in 0..24 {
            let np = [
                perms4[s][perms4[p][0] as usize],
                perms4[s][perms4[p][1] as usize],
                perms4[s][perms4[p][2] as usize],
                perms4[s][perms4[p][3] as usize],
            ];
            relabel_p[s][p] = *perm4_to_id.get(&np).unwrap() as u8;
        }
    }

    let mut orbits_set = HashSet::new();
    for p10 in 0..24 {
        for p01 in 0..24 {
            for p11 in 0..24 {
                let c = [0, p10, p01, p11];
                let d4 = [
                    [c[0], c[1], c[2], c[3]], [c[1], c[0], c[3], c[2]],
                    [c[2], c[3], c[0], c[1]], [c[3], c[2], c[1], c[0]],
                    [c[0], c[2], c[1], c[3]], [c[2], c[0], c[3], c[1]],
                    [c[1], c[3], c[0], c[2]], [c[3], c[1], c[2], c[0]],
                ];
                let mut best = [255u8; 4];
                for d in d4 {
                    let s = inv_p[d[0]];
                    let cand = [relabel_p[s][d[0]], relabel_p[s][d[1]], relabel_p[s][d[2]], relabel_p[s][d[3]]];
                    if cand < best { best = cand; }
                }
                orbits_set.insert(best);
            }
        }
    }
    let mut orbits: Vec<[u8; 4]> = orbits_set.into_iter().collect();
    orbits.sort();
    assert_eq!(orbits.len(), 1966);

    let mut surv_orbits = 0usize;
    let mut surv_d0 = 0usize;
    let mut surv_tier1 = 0usize;
    let mut max_tier2 = 0usize;
    let mut fails = 0usize;

    for &orb in &orbits {
        let p = [[orb[0] as usize, orb[2] as usize], [orb[1] as usize, orb[3] as usize]];
        let top = [[perms4[p[0][0]][0] as usize, perms4[p[0][1]][0] as usize],
                   [perms4[p[1][0]][0] as usize, perms4[p[1][1]][0] as usize]];
        let mut dom = [false; 4];
        for k in 0..4 {
            for m in 0..4 {
                if m != k && (0..2).all(|i| (0..2).all(|j| ranks4[p[i][j]][m] < ranks4[p[i][j]][k])) {
                    dom[k] = true;
                }
            }
        }
        let mut u2_pair = [0usize; 6];
        let mut u2_const = [false; 6];
        let mut c3_u2 = 0usize;
        for (pi, &(k1, k2)) in PAIRS4.iter().enumerate() {
            let mut b = 0usize;
            for i in 0..2 {
                for j in 0..2 {
                    if ranks4[p[i][j]][k2] < ranks4[p[i][j]][k1] {
                        b |= 1 << (2 * i + j);
                    }
                }
            }
            u2_pair[pi] = b;
            u2_const[pi] = b == 0 || b == 15;
            if !dom[k1] && !dom[k2] && !u2_const[pi] { c3_u2 += 2; }
        }
        let em_i0 = edge_envelope_masks4(&ranks4[p[0][0]], &ranks4[p[0][1]], top[0][0], top[0][1]);
        let em_i1 = edge_envelope_masks4(&ranks4[p[1][0]], &ranks4[p[1][1]], top[1][0], top[1][1]);
        let em_j0 = edge_envelope_masks4(&ranks4[p[0][0]], &ranks4[p[1][0]], top[0][0], top[1][0]);
        let em_j1 = edge_envelope_masks4(&ranks4[p[0][1]], &ranks4[p[1][1]], top[0][1], top[1][1]);
        let eb_max = |v: &[u8]| v.iter().map(|m| m.count_ones() as usize).max().unwrap_or(0);
        let any_dom_cnt = dom.iter().filter(|&&x| x).count();
        let max_z = if any_dom_cnt >= 2 { 0 } else if any_dom_cnt == 1 { 2 } else { 7 };
        if 4 + (4 - any_dom_cnt) + eb_max(&em_i0) + eb_max(&em_i1) + eb_max(&em_j0) + eb_max(&em_j1) + c3_u2 + max_z <= 34 {
            continue;
        }
        surv_orbits += 1;

        for d0m in 0..256usize {
            let d0 = |j: usize, k: usize| ((d0m >> (4 * j + k)) & 1) == 1;
            let mut n111_max = 0usize;
            for i in 0..2 {
                for j in 0..2 {
                    if d0(j, top[i][j]) == (i == 1) { n111_max += 1; }
                }
            }
            let mut n221_max = 0usize;
            for k in 0..4 {
                if !dom[k] && d0(0, k) != d0(1, k) { n221_max += 1; }
            }
            let mut d0_pair = [0usize; 6];
            let mut c3_max = 0usize;
            let mut ok_j0 = [false; 6];
            let mut ok_j1 = [false; 6];
            for (pi, &(k1, k2)) in PAIRS4.iter().enumerate() {
                let mut b = 0usize;
                for j in 0..2 {
                    if d0(j, k1) { b |= 1 << (2 * j); }
                    if d0(j, k2) { b |= 1 << (2 * j + 1); }
                }
                d0_pair[pi] = b;
                ok_j0[pi] = !dom[k1] && !dom[k2] && d0(0, k1) != d0(0, k2);
                ok_j1[pi] = !dom[k1] && !dom[k2] && d0(1, k1) != d0(1, k2);
                if !dom[k1] && !dom[k2] && !u2_const[pi] && b != 0 && b != 15 { c3_max += 2; }
            }
            let e_edge = |ms: &[u8], ok_p: &[bool; 6]| {
                ms.iter()
                    .map(|&m| (0..6).filter(|&pi| ((m >> pi) & 1) == 1 && ok_p[pi]).count())
                    .max()
                    .unwrap_or(0)
            };
            let e_j0 = e_edge(&em_j0, &ok_j0);
            let e_j1 = e_edge(&em_j1, &ok_j1);
            if n111_max + n221_max + eb_max(&em_i0) + eb_max(&em_i1) + e_j0 + e_j1 + c3_max + max_z <= 34 {
                continue;
            }
            surv_d0 += 1;

            for d1m in 0..256usize {
                let d1 = |i: usize, k: usize| ((d1m >> (4 * i + k)) & 1) == 1;
                let mut n111 = 0usize;
                for i in 0..2 {
                    for j in 0..2 {
                        let t = top[i][j];
                        if d0(j, t) == (i == 1) && d1(i, t) == (j == 1) { n111 += 1; }
                    }
                }
                let mut c221 = [0usize; 4];
                for k in 0..4 {
                    if !dom[k] && d0(0, k) != d0(1, k) && d1(0, k) != d1(1, k) { c221[k] = 1; }
                }
                let n221: usize = c221.iter().sum();
                let mut ok_i0 = [false; 6];
                let mut ok_i1 = [false; 6];
                let mut d1_pair = [0usize; 6];
                let mut c3_d = 0usize;
                for (pi, &(k1, k2)) in PAIRS4.iter().enumerate() {
                    let mut b = 0usize;
                    for i in 0..2 {
                        if d1(i, k1) { b |= 1 << (2 * i); }
                        if d1(i, k2) { b |= 1 << (2 * i + 1); }
                    }
                    d1_pair[pi] = b;
                    ok_i0[pi] = !dom[k1] && !dom[k2] && d1(0, k1) != d1(0, k2);
                    ok_i1[pi] = !dom[k1] && !dom[k2] && d1(1, k1) != d1(1, k2);
                    if !dom[k1] && !dom[k2] && !u2_const[pi]
                        && d0_pair[pi] != 0 && d0_pair[pi] != 15 && b != 0 && b != 15
                    {
                        c3_d += 2;
                    }
                }
                let e_i0 = e_edge(&em_i0, &ok_i0);
                let e_i1 = e_edge(&em_i1, &ok_i1);
                if n111 + n221 + e_i0 + e_i1 + e_j0 + e_j1 + c3_d + max_z <= 34 {
                    continue;
                }
                surv_tier1 += 1;

                let mut c3_q = [0usize; 6];
                let mut np_q = [0usize; 6];
                for pi in 0..6 {
                    let (k1, k2) = PAIRS4[pi];
                    if dom[k1] || dom[k2] { continue; }
                    let bits = d0_pair[pi] | (d1_pair[pi] << 4) | (u2_pair[pi] << 8);
                    c3_q[pi] = q3_c3[bits] as usize;
                    np_q[pi] = q3_np[bits] as usize;
                }
                let mut best = 0usize;
                for xm in 0..16usize {
                    let x = [xm & 1, (xm >> 1) & 1, (xm >> 2) & 1, (xm >> 3) & 1];
                    if (0..4).any(|k| x[k] > c221[k]) { continue; }
                    let sx: usize = x.iter().sum();
                    for &m0 in &em_i0 {
                        for &m1 in &em_i1 {
                            for &n0 in &em_j0 {
                                for &n1 in &em_j1 {
                                    let mut s = 0usize;
                                    for pi in 0..6 {
                                        let (k1, k2) = PAIRS4[pi];
                                        let e = (if ((m0 >> pi) & 1) == 1 && ok_i0[pi] { 1 } else { 0 })
                                              + (if ((m1 >> pi) & 1) == 1 && ok_i1[pi] { 1 } else { 0 })
                                              + (if ((n0 >> pi) & 1) == 1 && ok_j0[pi] { 1 } else { 0 })
                                              + (if ((n1 >> pi) & 1) == 1 && ok_j1[pi] { 1 } else { 0 });
                                        let room = np_q[pi].saturating_sub(x[k1] + x[k2]);
                                        s += (e + c3_q[pi]).min(room);
                                    }
                                    let tot = n111 + sx + s + max_z;
                                    if tot > best { best = tot; }
                                }
                            }
                        }
                    }
                }
                if best > max_tier2 { max_tier2 = best; }
                if best > 34 { fails += 1; }
            }
        }
    }

    assert_eq!(surv_orbits, 76);
    assert_eq!(surv_d0, 82);
    assert_eq!(fails, 0);
    assert_eq!(max_tier2, 33);

    // Soundness check on G29's own sign pattern!
    let mut g29_p = [[0usize; 2]; 2];
    for i in 0..2 {
        for j in 0..2 {
            let mut ord = [0u8, 1, 2, 3];
            ord.sort_by(|&a, &b| U2[i][j][b as usize].partial_cmp(&U2[i][j][a as usize]).unwrap());
            g29_p[i][j] = *perm4_to_id.get(&ord).unwrap();
        }
    }
    let mut g29_top = [[0usize; 2]; 2];
    for i in 0..2 { for j in 0..2 { g29_top[i][j] = perms4[g29_p[i][j]][0] as usize; } }
    let g29_d0 = |j: usize, k: usize| D0[j][k] > 0.0;
    let g29_d1 = |i: usize, k: usize| D1[i][k] > 0.0;
    let mut g29_n111 = 0usize;
    for i in 0..2 { for j in 0..2 { let t = g29_top[i][j]; if g29_d0(j,t)==(i==1) && g29_d1(i,t)==(j==1) { g29_n111+=1; } } }
    assert_eq!(g29_n111, 3);
    // Compute exact Tier-2 bound for G29's sign pattern:
    let mut g29_c3q = [0usize; 6];
    let mut g29_npq = [0usize; 6];
    let mut g29_ok_i0 = [false; 6]; let mut g29_ok_i1 = [false; 6];
    let mut g29_ok_j0 = [false; 6]; let mut g29_ok_j1 = [false; 6];
    for (pi, &(k1, k2)) in PAIRS4.iter().enumerate() {
        let mut b0 = 0usize; let mut b1 = 0usize; let mut b2 = 0usize;
        for j in 0..2 { if g29_d0(j,k1) { b0 |= 1<<(2*j); } if g29_d0(j,k2) { b0 |= 1<<(2*j+1); } }
        for i in 0..2 { if g29_d1(i,k1) { b1 |= 1<<(2*i); } if g29_d1(i,k2) { b1 |= 1<<(2*i+1); } }
        for i in 0..2 { for j in 0..2 { if ranks4[g29_p[i][j]][k2] < ranks4[g29_p[i][j]][k1] { b2 |= 1<<(2*i+j); } } }
        let bits = b0 | (b1 << 4) | (b2 << 8);
        g29_c3q[pi] = q3_c3[bits] as usize;
        g29_npq[pi] = q3_np[bits] as usize;
        g29_ok_i0[pi] = g29_d1(0, k1) != g29_d1(0, k2);
        g29_ok_i1[pi] = g29_d1(1, k1) != g29_d1(1, k2);
        g29_ok_j0[pi] = g29_d0(0, k1) != g29_d0(0, k2);
        g29_ok_j1[pi] = g29_d0(1, k1) != g29_d0(1, k2);
    }
    let mut g29_c221 = [0usize; 4];
    for k in 0..4 { if g29_d0(0,k)!=g29_d0(1,k) && g29_d1(0,k)!=g29_d1(1,k) { g29_c221[k]=1; } }
    let em_i0 = edge_envelope_masks4(&ranks4[g29_p[0][0]], &ranks4[g29_p[0][1]], g29_top[0][0], g29_top[0][1]);
    let em_i1 = edge_envelope_masks4(&ranks4[g29_p[1][0]], &ranks4[g29_p[1][1]], g29_top[1][0], g29_top[1][1]);
    let em_j0 = edge_envelope_masks4(&ranks4[g29_p[0][0]], &ranks4[g29_p[1][0]], g29_top[0][0], g29_top[1][0]);
    let em_j1 = edge_envelope_masks4(&ranks4[g29_p[0][1]], &ranks4[g29_p[1][1]], g29_top[0][1], g29_top[1][1]);
    let mut g29_ub = 0usize;
    for xm in 0..16usize {
        let x = [xm&1, (xm>>1)&1, (xm>>2)&1, (xm>>3)&1];
        if (0..4).any(|k| x[k] > g29_c221[k]) { continue; }
        let sx: usize = x.iter().sum();
        for &m0 in &em_i0 { for &m1 in &em_i1 { for &n0 in &em_j0 { for &n1 in &em_j1 {
            let mut s = 0usize;
            for pi in 0..6 {
                let (k1, k2) = PAIRS4[pi];
                let e = (if ((m0>>pi)&1)==1 && g29_ok_i0[pi] {1} else {0})
                      + (if ((m1>>pi)&1)==1 && g29_ok_i1[pi] {1} else {0})
                      + (if ((n0>>pi)&1)==1 && g29_ok_j0[pi] {1} else {0})
                      + (if ((n1>>pi)&1)==1 && g29_ok_j1[pi] {1} else {0});
                s += (e + g29_c3q[pi]).min(g29_npq[pi].saturating_sub(x[k1] + x[k2]));
            }
            g29_ub = g29_ub.max(g29_n111 + sx + s + 7);
        }}}}
    }
    assert!(g29_ub >= 29 && g29_ub <= 34, "G29 soundness check failed: {}", g29_ub);

    println!(
        "[PASS] Check 2 (2x2x4 Upper Bound): all 21,743,271,936 generic sign patterns verified in {:.3}s!",
        t0.elapsed().as_secs_f64()
    );
    println!(
        "       1,966 S4xD4 orbits -> {} surviving orbits -> {} (orbit,d0) -> {} Tier-1 -> max_tot = {} (fails > 34: {})",
        surv_orbits, surv_d0, surv_tier1, max_tier2, fails
    );
    println!(
        "       Soundness cross-check: G29's own sign pattern receives model bound {} (>= 29).",
        g29_ub
    );
}

// ============================================================================
// Part 3: Full 2x2x4 Game G_ray7 Realizing All 7 Strictly Regular (2,2,3) Nash Equilibria
// ============================================================================

fn verify_ray_sharpness_7() {
    let d0_r: [[f64; 4]; 2] = [[-5.0, 2.0, 1.0, -5.0], [4.0, 2.0, 2.0, -4.0]];
    let d1_r: [[f64; 4]; 2] = [[-3.0, -1.0, 4.0, -3.0], [5.0, -5.0, 0.0, 3.0]];
    let u2_r: [[[f64; 4]; 2]; 2] = [
        [[0.0, -178.0, -373.0, -113.0], [0.0, 62.0, 179.0, 55.0]],
        [[0.0, 6.0, 15.0, -45.0], [0.0, -10.0, -73.0, -5.0]],
    ];
    let eval_u2_r = |u: f64, v: f64, k: usize| -> f64 {
        (1.0 - u) * (1.0 - v) * u2_r[0][0][k]
            + u * (1.0 - v) * u2_r[1][0][k]
            + (1.0 - u) * v * u2_r[0][1][k]
            + u * v * u2_r[1][1][k]
    };
    let u2_dx_r = |v: f64, k: usize| -> f64 {
        (1.0 - v) * (u2_r[1][0][k] - u2_r[0][0][k]) + v * (u2_r[1][1][k] - u2_r[0][1][k])
    };
    let u2_dy_r = |u: f64, k: usize| -> f64 {
        (1.0 - u) * (u2_r[0][1][k] - u2_r[0][0][k]) + u * (u2_r[1][1][k] - u2_r[1][0][k])
    };
    let mut hits = 0usize;
    let mut min_z = f64::INFINITY;
    let mut min_slack = f64::INFINITY;
    for d in 0..4usize {
        let act: Vec<usize> = (0..4).filter(|&k| k != d).collect();
        let (k1, k2, k3) = (act[0], act[1], act[2]);
        let bil = |ka: usize, kb: usize| -> (f64, f64, f64, f64) {
            let v00 = u2_r[0][0][kb] - u2_r[0][0][ka];
            let v10 = u2_r[1][0][kb] - u2_r[1][0][ka];
            let v01 = u2_r[0][1][kb] - u2_r[0][1][ka];
            let v11 = u2_r[1][1][kb] - u2_r[1][1][ka];
            (v00, v10 - v00, v01 - v00, v11 - v10 - v01 + v00)
        };
        let (a0, ax, ay, axy) = bil(k1, k2);
        let (b0, bx, by, bxy) = bil(k1, k3);
        let qa = ax * bxy - bx * axy;
        let qb = a0 * bxy + ax * by - b0 * axy - bx * ay;
        let qc = a0 * by - b0 * ay;
        for u in solve_quad(qa, qb, qc) {
            let den = ay + axy * u;
            if den.abs() < 1e-12 { continue; }
            let v = -(a0 + ax * u) / den;
            if u > 1e-9 && u < 1.0 - 1e-9 && v > 1e-9 && v < 1.0 - 1e-9 {
                let vals = [eval_u2_r(u, v, 0), eval_u2_r(u, v, 1), eval_u2_r(u, v, 2), eval_u2_r(u, v, 3)];
                let mx = vals[k1];
                if (vals[k2] - mx).abs() < 1e-9 && (vals[k3] - mx).abs() < 1e-9 && vals[d] < mx - 1e-6 {
                    // Solve Player 0 & Player 1 indifference for Player 2 weights z[k1], z[k2], z[k3]
                    let r0 = |k: usize| (1.0 - v) * d0_r[0][k] + v * d0_r[1][k];
                    let r1 = |k: usize| (1.0 - u) * d1_r[0][k] + u * d1_r[1][k];
                    let m00 = r0(k2) - r0(k1);
                    let m01 = r0(k3) - r0(k1);
                    let m10 = r1(k2) - r1(k1);
                    let m11 = r1(k3) - r1(k1);
                    let det_m = m00 * m11 - m01 * m10;
                    assert!(det_m.abs() > 1e-9);
                    let z2 = (-r0(k1) * m11 + r1(k1) * m01) / det_m;
                    let z3 = (-m00 * r1(k1) + m10 * r0(k1)) / det_m;
                    let z1 = 1.0 - z2 - z3;
                    assert!(z1 > 0.05 && z2 > 0.05 && z3 > 0.05);
                    let j00 = u2_dx_r(v, k2) - u2_dx_r(v, k1);
                    let j01 = u2_dy_r(u, k2) - u2_dy_r(u, k1);
                    let j10 = u2_dx_r(v, k3) - u2_dx_r(v, k1);
                    let j11 = u2_dy_r(u, k3) - u2_dy_r(u, k1);
                    let det_j = det_m * (j00 * j11 - j01 * j10);
                    assert!(det_j.abs() > 1e-6);
                    min_z = min_z.min(z1).min(z2).min(z3);
                    min_slack = min_slack.min(mx - vals[d]);
                    hits += 1;
                }
            }
        }
    }
    assert_eq!(hits, 7, "Expected 7 strictly regular (2,2,3) Nash equilibria!");
    println!(
        "[PASS] Check 3 (Ray Theorem Game-Theoretic Sharpness): full 2x2x4 game G_ray7 realizes all 7 strictly regular (2,2,3) Nash equilibria! (min z_k = {:.4}, min u2 slack = {:.4})",
        min_z, min_slack
    );
}

fn main() {
    verify_g29();
    verify_upper_bound_224();
    verify_ray_sharpness_7();
    println!("\nALL CHECKS PASSED!");
}
