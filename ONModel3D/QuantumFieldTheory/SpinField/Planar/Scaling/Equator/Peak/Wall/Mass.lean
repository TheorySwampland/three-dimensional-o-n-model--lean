module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet.Sum
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! # The original reflected square series

Absorb a small multiple of the exponential envelope before summing
the readings on the integer mesh. No summability is assumed on a
continuum of planes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall

open Critical NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open Selection Selection.Observation.Estimate
open Selection.Observation.Estimate.Discrete (Raw signal signal_nonneg)
open Speed (exponential error spacing)
open Set MeasureTheory Real
open Peak (weight_pos weight_le_one summable_weighted summable_error_sq)
open Selection.Speed
open scoped Topology

variable {V : ℝ → Raw} {t₀ α κ ξ β γ ν ν₀ K C : ℝ} {T : Template (signal V)}
  {μ : ProbabilityMeasure (SpinConfiguration 2)}
  {Z : Type*} [TopologicalSpace Z] {Y : ℝ → Z} {F O L : Set Z} {m : Z → ℝ}

private theorem absorb
    (h : Table V T α κ ξ t₀ K) (hν : 0 < ν)
    {f : ℕ → ℝ} (hf : Summable (fun n => f n ^ 2))
    (hb : ∀ s ≥ t₀, signal V s ≤
      exponential (signal V) t₀ ν ⌊s⌋₊ / (2 * exp (ν*(|t₀|+1))) + f ⌊s⌋₊) :
    Summable (fun j : ℕ => exponential (signal V) t₀ ν j ^ 2) := by
  obtain ⟨hr,ht⟩ := summable_weighted hν (fun n => sq_nonneg (f n)) hf
  let C := Real.exp (ν*(|t₀|+1))
  have hc : 0 < C := Real.exp_pos _
  let E := exponential (signal V) t₀ ν
  have hp (x : ℝ) : 0 ≤ E x :=
    exponential_nonneg hν.le (fun _ _ => signal_nonneg ..) h.cap _
  refine ((ht.mul_left (C^2)).mul_left 4).of_nonneg_of_le (fun _ => sq_nonneg _) fun j => ?_
  let B := C^2 * (∑' n : ℕ, Peak.weight ν j n * (f n)^2)
  have hB : 0 ≤ B := mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ =>
    mul_nonneg (weight_pos ..).le (sq_nonneg _))
  have hu : E j ≤ E j / 2 + sqrt B := by
    apply ciSup_le
    intro s
    let n := ⌊(s:ℝ)⌋₊
    have hd : |(s:ℝ)-n| ≤ |t₀|+1 := by
      unfold n
      rcases le_total 0 (s:ℝ) with h₀|h₀
      · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le h₀))]
        linarith only [Nat.lt_floor_add_one (s:ℝ),abs_nonneg t₀]
      rw [Nat.floor_of_nonpos h₀,Nat.cast_zero,sub_zero,abs_of_nonpos h₀]
      linarith only [show t₀ ≤ (s:ℝ) from s.property,neg_le_abs t₀]
    have he : Real.exp (-ν * |(s:ℝ)-j|) ≤ C * Peak.weight ν j n := by
      unfold C
      rw [Peak.weight,← Real.exp_add,Real.exp_le_exp]
      have hw := abs_sub_le (j:ℝ) (s:ℝ) n
      rw [abs_sub_comm (j:ℝ) (s:ℝ)] at hw
      linarith only [mul_le_mul_of_nonneg_left hw hν.le,mul_le_mul_of_nonneg_left hd hν.le]
    have hz : Peak.weight ν j n * E n ≤ E j := by
      refine (mul_le_mul_of_nonneg_left
        (exponential_le_mul hν.le (fun _ _ => signal_nonneg ..) h.cap n j)
        (weight_pos ..).le).trans_eq ?_
      rw [Peak.weight, abs_sub_comm,← mul_assoc,← exp_add, neg_mul, neg_add_cancel,exp_zero,one_mul]
    refine (mul_le_mul he (hb s s.property) (signal_nonneg ..)
      (mul_nonneg hc.le (weight_pos ..).le)).trans ?_
    rw [mul_add]
    apply add_le_add
    · change C * Peak.weight ν j n * (E n / (2*C)) ≤ E j / 2
      rw [show C * Peak.weight ν j n * (E n / (2*C)) =
          Peak.weight ν j n * E n / 2 by field_simp]
      exact div_le_div_of_nonneg_right hz two_pos.le
    apply Real.le_sqrt_of_sq_le
    unfold B
    rw [mul_pow,mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (sq_le (weight_pos ..).le (weight_le_one hν.le j n))
        (sq_nonneg _)).trans ((hr j).le_tsum n (fun _ _ =>
          mul_nonneg (weight_pos ..).le (sq_nonneg _)))) (sq_nonneg _)
  have hv : E j ≤ 2 * sqrt B := by linarith only [hu]
  exact (pow_le_pow_left₀ (hp _) hv 2).trans_eq (by
    rw [mul_pow,sq_sqrt hB]; norm_num; rfl)

open Rigid.Quiet (block)
open Shell (mirror mirror_nonneg)

/-- Square summability of a single reflected lattice experiment
propagates to the full exponential envelope. -/
theorem Table.reflected (h : Table V T α κ ξ t₀ K)
    (hμ : IsFreeBoundaryState betaChi μ) (hν : 0 < ν) (hu : ν ≤ 1)
    (hs : Summable (fun j : ℕ => mirror μ (T.X j) (terminal j) ^ 2)) :
    Summable (fun j : ℕ => exponential (signal V) t₀ ν j ^ 2) := by
  obtain ⟨A,hA,hb⟩ := block h 1
  let C := exp (ν * (|t₀|+1))
  have hc : 0 < C := exp_pos _
  let ε := min 1 (1/(2*C*A))
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨D,hD,hu'⟩ := h.terminal_control hμ Current.bounded_twist
    hε
  obtain ⟨Q,hQ⟩ := eventually_atTop.mp (hu' _ (half_pos h.power) (half_lt_self h.power))
  obtain ⟨P,hP⟩ := eventually_atTop.mp hb
  obtain ⟨N,hN⟩ := exists_nat_gt (max (max P Q) 0)
  let f (j : ℕ) := if j < N then K else
    A * (D * mirror μ (T.X j) (terminal j) + 2 * error (ξ/2) j)
  refine absorb h hν (f := f) ?_ ?_
  · refine (((hs.mul_left (D^2)).add
      ((summable_error_sq (half_pos h.power)).mul_left ((2:ℝ)^2))).mul_left
        ((A^2)*2)).of_norm_bounded_eventually ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop N] with j hj
    unfold f
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),ite_eq_right hj.not_gt,
      mul_pow A, mul_assoc (A^2),← mul_pow D,← mul_pow (2:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg A)
    exact add_sq_le
  intro s hs
  let E := exponential (signal V) t₀ ν
  have hE (i : ℕ) : 0 ≤ E i := exponential_nonneg hν.le
    (fun _ _ => signal_nonneg ..) h.cap _
  let i := ⌊s⌋₊
  change signal V s ≤ E i / (2*C) + f i
  have hep := hE i
  by_cases hi : i < N
  · rw [show f i = K by unfold f; rw [ite_eq_left hi]]
    exact (h.cap _ hs).trans (le_add_of_nonneg_left (by positivity))
  have hn : 0 < (i:ℝ) := ((le_max_right _ _).trans_lt hN).trans_le
    (Nat.cast_le.mpr (le_of_not_gt hi))
  have hz : 0 ≤ s := by
    by_contra! hn'
    have hh : i = 0 := Nat.floor_of_nonpos hn'.le
    rw [hh,Nat.cast_zero] at hn
    exact hn.false
  have hi' := Nat.floor_le hz
  have hq := ((le_max_right _ _).trans (le_max_left _ _)).trans
    (hN.le.trans (Nat.cast_le.mpr (not_lt.mp hi)))
  have hp' := ((le_max_left _ _).trans (le_max_left _ _)).trans
    (hN.le.trans (Nat.cast_le.mpr (not_lt.mp hi)))
  have he := Speed.error_pos (ξ/2) i
  have ht := hQ _ hq ν (E i + error (ξ/2) i) hν hu (by change E i ≤ _; linarith)
    (le_add_of_nonneg_left hep)
  have hs' := hP s (hp'.trans hi') _ hi' (by linarith only [Nat.lt_floor_add_one s])
  have herr := error_antitone (half_pos h.power) (Nat.cast_nonneg _) hz hi'
  have h₀ : ε ≤ 1 := min_le_left ..
  have h₁ : A * ε ≤ A * (1 / (2*C*A)) := mul_le_mul_of_nonneg_left (min_le_right ..) hA.le
  have heq : A * (1 / (2*C*A)) = 1/(2*C) := by field_simp
  unfold f
  rw [ite_eq_right hi,show E i / (2*C) = A * (1/(2*C*A)) * E i by rw [heq,one_div,inv_mul_eq_div]]
  linarith only [hs',mul_le_mul_of_nonneg_left ht hA.le,mul_le_mul_of_nonneg_left herr hA.le,
    mul_le_mul_of_nonneg_right h₁ hep,
    mul_le_mul_of_nonneg_right h₀ (mul_pos hA he).le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall
