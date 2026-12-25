module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path.Moment
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path.Algebra
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The weight in a field: its equation at one site, and its dependence on the
product of the field direction with itself only, plateau/tilted.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path

open Filter MeasureTheory
open Length (pole)
open LeeYang (prior)
open QuantumFieldTheory.SpinField.NonGaussian

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+}
  (g : Bridge.Graph I E) (f : I → ℝ) (H : Fin N → ℂ)

/-- The weight in the field of the direction `H` along the window. -/
def field (hN : 2 ≤ N.val) : Table I := state g 0 0 f 0 0 H 0 0 hN

omit [DecidableEq I] in
theorem field_eq (hN : 2 ≤ N.val) (φ ψ : I → ℝ) (u v : Fin N → ℂ) :
    state g φ ψ f u v H 0 0 hN = field g f H hN := by
  refine ext_inside fun q hq => ?_
  rw [field, state, state, tab_apply _ hq, tab_apply _ hq]
  exact congrArg (fun G => value g G q) (funext fun ξ => by simp only [mono, pow_zero])

omit [Fintype E] in
theorem lin_pt (x : I) (c : Fin N) (ξ : Field I N) :
    lin (pt x) (Pi.single c 1) ξ = (ξ x c : ℂ) := by
  rw [lin, Finset.sum_eq_single_of_mem x (Finset.mem_univ x),
    Finset.sum_eq_single_of_mem c (Finset.mem_univ c)]
  · simp [pt]
  · intro d _ hd
    simp [hd]
  · intro a _ ha
    simp [pt, ha]

omit [Fintype I] [Fintype E] [DecidableEq I] in
theorem spread_norm {q : I → ℝ} (hq : 0 ≤ q) (σ : I → Spin N) (x : I) :
    ∑ c, ((spread' q σ x c : ℝ) : ℂ) ^ 2 = q x := by
  have h : ∑ c, (spread' q σ x c) ^ 2 = q x := by
    rw [← EuclideanSpace.real_norm_sq_eq]
    change ‖√(q x) • (σ x).val‖ ^ 2 = q x
    rw [norm_smul, mem_sphere_zero_iff_norm.mp (σ x).property, mul_one, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (hq x)]
  exact_mod_cast h

/-- The equation of the weight at one site. -/
theorem isWeight_field (hN : 2 ≤ N.val) :
    IsWeight g (half N) (dot H H / 4) f (field g f H hN) := by
  intro x
  have h1 (c : Fin N) : state g (pt x) 0 f (Pi.single c 1) 0 H 1 0 hN =
      (1 / 2 * H c) • (link g (pt x) f).val (field g f H hN) := by
    have h := state_succ g (pt x) 0 f (Pi.single c 1) 0 H 0 0 hN
    rw [zero_add] at h
    rw [h]
    simp [dot, Pi.single_apply, field_eq]
  have h2 (c : Fin N) : state g (pt x) 0 f (Pi.single c 1) 0 H 2 0 hN =
      (1 / 2 : ℂ) • (link g (pt x) (pt x)).val (field g f H hN) +
        (1 / 4 * H c ^ 2) • (link g (pt x) f * link g (pt x) f).val (field g f H hN) := by
    have h := state_succ g (pt x) 0 f (Pi.single c 1) 0 H 1 0 hN
    rw [show 1 + 1 = 2 from rfl] at h
    have hd : dot (Pi.single c 1) H = H c := by simp [dot, Pi.single_apply]
    have hd' : dot (Pi.single c (1 : ℂ)) (Pi.single c 1 : Fin N → ℂ) = 1 := by
      simp [dot, Pi.single_apply]
    rw [h, h1, hd, hd', Nat.sub_self, field_eq,
      LinearMap.map_smul (link g (pt x) f).val (1 / 2 * H c), smul_smul]
    simp only [Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, zero_mul, zero_smul, add_zero]
    refine congrArg _ ?_
    change _ = (1 / 4 * H c ^ 2) • (link g (pt x) f).val ((link g (pt x) f).val (field g f H hN))
    congr 1
    ring
  refine ext_inside fun q hq => ?_
  have hs : ∑ c, (state g (pt x) 0 f (Pi.single c 1) 0 H 2 0 hN).val q =
      (q x : ℂ) * (field g f H hN).val q := by
    simp only [field, state, tab_apply _ hq]
    rw [← value_sum g _ fun c => (contDiff_mono (pt x) 0 f (Pi.single c 1) 0 H 2 0).continuous]
    simp only [value]
    rw [mul_left_comm, ← integral_const_mul (q x : ℂ)]
    refine congrArg _ (integral_congr_ae (Eventually.of_forall fun σ => ?_))
    simp only [mono, lin_pt, pow_zero, mul_one, one_mul]
    rw [← Finset.sum_mul, spread_norm hq.1, mul_assoc]
  rw [time_apply x _ hq]
  change _ = (field g f H hN).val q - (half N : ℂ) *
    ((link g (pt x) (pt x)).val (field g f H hN)).val q - dot H H / 4 *
      ((link g (pt x) f * link g (pt x) f).val (field g f H hN)).val q
  rw [scale, ← hs]
  simp only [h2]
  change _ - ∑ c, ((1 / 2 : ℂ) * ((link g (pt x) (pt x)).val (field g f H hN)).val q +
    (1 / 4 * H c ^ 2) * ((link g (pt x) f * link g (pt x) f).val (field g f H hN)).val q) = _
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, half, dot, ← Finset.mul_sum]
  simp only [← sq]
  push_cast
  ring

/-- The powers of the source depend on the product of its direction with itself only. -/
theorem powers_eq (hN : 2 ≤ N.val) {H H' : Fin N → ℂ} (h : dot H H = dot H' H') (n : ℕ) :
    state g f 0 f H 0 0 n 0 hN = state g f 0 f H' 0 0 n 0 hN := by
  have hz (H : Fin N → ℂ) : dot H 0 = 0 := by simp [dot]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [field_eq, field_eq]
    · rw [state_succ, state_succ, hz, hz, h, ih (n - 1) (by omega)]
      simp

omit [DecidableEq I] in
theorem value_exp (hN : 2 ≤ N.val) (H : Fin N → ℂ) {q : I → ℝ} (hq : Inside q) :
    HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ * (state g f 0 f H 0 0 n 0 hN).val q)
      ((field g f H hN).val q) := by
  have hs : Continuous fun σ : I → Spin N => spread' q σ :=
    continuous_spread.comp (continuous_const.prodMk continuous_id)
  have hl : Continuous fun σ : I → Spin N => lin f H (spread' q σ) :=
    (contDiff_lin f H).continuous.comp hs
  obtain ⟨C, hC⟩ := (isCompact_univ (X := I → Spin N)).exists_bound_of_continuousOn hl.continuousOn
  let W (σ : I → Spin N) : ℂ := Complex.exp (action g (spread' q σ))
  have hW : Continuous W := Complex.continuous_exp.comp (Complex.continuous_ofReal.comp
    ((contDiff_action g).continuous.comp hs))
  have hmain := hasSum_integral_of_dominated_convergence (μ := prior I N)
    (F := fun (n : ℕ) σ => (n.factorial : ℂ)⁻¹ * lin f H (spread' q σ) ^ n * W σ)
    (f := fun σ => Complex.exp (lin f H (spread' q σ)) * W σ)
    (fun n σ => (n.factorial : ℝ)⁻¹ * |C| ^ n * ‖W σ‖)
    (fun n => ((continuous_const.mul (hl.pow n)).mul hW).aestronglyMeasurable)
    (fun n => Eventually.of_forall fun σ => by
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
      gcongr
      exact (hC σ (Set.mem_univ σ)).trans (le_abs_self C))
    (Eventually.of_forall fun σ => ((Real.summable_pow_div_factorial |C|).congr fun n => by
      rw [div_eq_inv_mul]).mul_right _)
    (by
      simp only [tsum_mul_right]
      exact (continuous_const.mul hW.norm).integrable_of_hasCompactSupport (.of_compactSpace _))
    (Eventually.of_forall fun σ => by
      have h := (NormedSpace.expSeries_div_hasSum_exp (lin f H (spread' q σ))).mul_right (W σ)
      rw [← Complex.exp_eq_exp_ℂ] at h
      exact h.congr_fun fun n => by rw [div_eq_inv_mul])
  have h := hmain.mul_left (jacobian N q : ℂ)
  convert h using 1
  · funext n
    rw [state, tab_apply _ hq, value, ← mul_assoc, mul_comm (n.factorial : ℂ)⁻¹, mul_assoc,
      ← integral_const_mul]
    refine congrArg _ (integral_congr_ae (Eventually.of_forall fun σ => ?_))
    have : lin f (0 : Fin N → ℂ) (spread' q σ) = 0 := by simp [lin]
    simp only [mono, pow_zero, mul_one, this, Complex.exp_zero, W, mul_assoc]
  · rw [field, state, tab_apply _ hq, value]
    simp only [mono, pow_zero, one_mul, W]

/-- The weight depends on the product of the field direction with itself only. -/
theorem field_congr (hN : 2 ≤ N.val) {H H' : Fin N → ℂ} (h : dot H H = dot H' H') :
    field g f H hN = field g f H' hN := by
  refine ext_inside fun q hq => (value_exp g f hN H hq).unique ?_
  simp only [powers_eq g f hN h]
  exact value_exp g f hN H' hq

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path
end
