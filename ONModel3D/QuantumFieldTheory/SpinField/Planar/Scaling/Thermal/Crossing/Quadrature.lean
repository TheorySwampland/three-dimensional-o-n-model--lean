module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Moment
public import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.IntervalCases

/-! An exact quadrature for the rescaled Fourier coordinate `√2 m`.
Integer nodes keep the two jet polynomials integral. The weights include
`4^11 * 11!`, clearing the denominators of the Legendre moments and
the interpolation at nodes zero through eleven. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing

open Finset Polynomial

/-- Coefficient of the spin power `b` in the weight at node `j`. -/
def weightCoeff (j b : ℕ) : ℤ :=
  let v : List ℤ := match j with
    | 0 => [167423193907200, 479805032103936, 718999293788160, 503708374794240,
      315738779811840, 78301589667840, 28840534474752, 2361655296000,
      606763745280, 10899947520, 2179989504]
    | 1 => [0, -2486266725662720, -4426224852008960, -4122253574799360,
      -2673031674593280, -751281910579200, -278824896430080, -24482493235200,
      -6297747456000, -118082764800, -23616552960]
    | 2 => [0, 6925035398758400, 14329907479838720, 15871554072084480,
      10618871784407040, 3299825890099200, 1233811081789440, 115442555289600,
      29732634624000, 581330534400, 116266106880]
    | 3 => [0, -13705739344281600, -31280698459422720, -37962744154030080,
      -26094296330403840, -8762258895667200, -3299699329597440, -326871259545600,
      -84292927488000, -1716741734400, -343348346880]
    | 4 => [0, 20308530309365760, 49049395663994880, 62488759668572160,
      43914660497326080, 15632595733708800, 5926657531576320, 617591026483200,
      159466232217600, 3378983731200, 675796746240]
    | 5 => [0, -22575707766915072, -56414911667896320, -73966869471559680,
      -52906681203425280, -19674685038919680, -7505669709103104, -817677729792000,
      -211400848834560, -4654277591040, -930855518208]
    | 6 => [0, 18731167415009280, 47847921093181440, 63918106120028160,
      46361807715041280, 17819742869913600, 6836723216547840, 774186939187200,
      200413701734400, 4577977958400, 915595591680]
    | 7 => [0, -11438065818009600, -29663243135877120, -40147384302305280,
      -29445721360957440, -11609552270131200, -4476975411363840, -524251142553600,
      -135886012416000, -3215484518400, -643096903680]
    | 8 => [0, 4995906168422400, 13099246886584320, 17900954745569280,
      13247581850173440, 5328820843315200, 2064381027287040, 248845801881600,
      64582189056000, 1580492390400, 316098478080]
    | 9 => [0, -1478652969615360, -3909370333102080, -5382190619688960,
      -4012441447956480, -1640196852940800, -638012078161920, -78861120307200,
      -20491901337600, -517747507200, -103549501440]
    | 10 => [0, 265956135796736, 707744088719360, 980132969840640,
      735162704855040, 304505778339840, 118880156516352, 15017705472000,
      3907025633280, 101732843520, 20346568704]
    | 11 => [0, -21967834972160, -58766057799680, -81773828505600,
      -61651314278400, -25817736806400, -10112123535360, -1301938176000,
      -339109478400, -9083289600, -1816657920]
    | _ => []
  v.getD b 0

/-- Integer coefficients of `4^11 * 11! * (√2)^n` times the `n`th moment. -/
private def scaled (n b : ℕ) : ℤ :=
  let v : List ℤ := match n with
    | 0 => [167423193907200]
    | 2 => [0, 167423193907200, 167423193907200]
    | 4 => [0, -167423193907200, 83711596953600, 502269581721600,
      251134790860800]
    | 6 => [0, 669692775628800, -167423193907200, -1255673954304000,
      418557984768000, 1255673954304000, 418557984768000]
    | 8 => [0, -5692388592844800, 753404372582400, 9961680037478400,
      -1611448241356800, -5859811786752000, 1464952946688000, 2929905893376000,
      732476473344000]
    | 10 => [0, 83041904177971200, -6362081368473600, -141891156836352000,
      12556739543040000, 76910029701120000, -9229203564134400, -21974294200320000,
      4394858840064000, 6592288260096000, 1318457652019200]
    | _ => []
  v.getD b 0

private def accumulate (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => accumulate f n + f n

private theorem accumulate_eq (f : ℕ → ℤ) (n : ℕ) :
    accumulate f n = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp [accumulate]
  | succ n ih => rw [accumulate, ih, sum_range_succ]

set_option maxHeartbeats 1500000 in
private theorem exact_weights : ∀ n : Fin 12, ∀ b : Fin 11,
    accumulate (fun j => weightCoeff j b * (j : ℤ) ^ (n : ℕ)) 12 = scaled n b := by
  decide +kernel

private theorem coeff_identity (n b : ℕ) (hn : n ≤ 11) (hb : b < 11) :
    (∑ j ∈ range 12, (weightCoeff j b : ℝ) * (j : ℝ) ^ n) = (scaled n b : ℝ) := by
  have h := exact_weights ⟨n, by omega⟩ ⟨b, hb⟩
  rw [accumulate_eq] at h
  exact_mod_cast h

private theorem scale_sqrt (L : ℝ) (n : ℕ) (hn : n ≤ 11) :
    Real.sqrt 2 ^ n * moment L n = 2 ^ (n / 2) * moment L n := by
  by_cases he : n % 2 = 0
  · conv_lhs => lhs; arg 2; rw [show n = 2 * (n / 2) by omega]
    rw [pow_mul, Real.sq_sqrt (by norm_num)]
  · interval_cases n <;> first | exact (he rfl).elim | norm_num [moment]

set_option maxHeartbeats 2000000 in
private theorem scaled_eq (L : ℝ) (n : ℕ) (hn : n ≤ 11) :
    (∑ b ∈ range 11, (scaled n b : ℝ) * L ^ b) =
      (4 ^ 11 * (Nat.factorial 11 : ℝ)) * (Real.sqrt 2 ^ n * moment L n) := by
  rw [scale_sqrt L n hn]
  interval_cases n <;>
    norm_num [sum_range_succ, scaled, moment, Nat.factorial] <;> ring

/-- The weight for integer rescaled Fourier coordinate `j`. -/
def weight (L : ℝ) (j : ℕ) : ℝ :=
  ∑ b ∈ range 11, (weightCoeff j b : ℝ) * L ^ b

theorem quadrature_pow (l n : ℕ) (hn : n ≤ 11) :
    (∑ j ∈ range 12, weight l j * (j : ℝ) ^ n) =
      (4 ^ 11 * (Nat.factorial 11 : ℝ)) * angular l (fun m => (Real.sqrt 2 * m) ^ n) := by
  simp only [weight, sum_mul, mul_pow]
  rw [sum_comm, angular_mul, angular_pow _ _ hn, ← scaled_eq _ _ hn]
  refine sum_congr rfl fun b hb => ?_
  rw [← coeff_identity n b hn (mem_range.mp hb), sum_mul]
  exact sum_congr rfl fun _ _ => mul_right_comm _ _ _

/-- Compute the angular average at an arbitrary spin from twelve
spin-independent nodes. The degree bound concerns the Fourier variable. -/
theorem quadrature (l : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ 11) :
    (∑ j ∈ range 12, weight l j * p.eval (j : ℝ)) =
      (4 ^ 11 * (Nat.factorial 11 : ℝ)) *
        angular l (fun m => p.eval (Real.sqrt 2 * m)) := by
  have hlt : p.natDegree < 12 := by omega
  simp only [eval_eq_sum_range' hlt, mul_sum, angular_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  rw [angular_mul, mul_left_comm _ (p.coeff n), ← quadrature_pow _ _ (by
    have := mem_range.mp hn; omega), mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing
