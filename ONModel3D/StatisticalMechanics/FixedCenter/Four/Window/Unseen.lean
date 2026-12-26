module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Window.Continuity

/-! The integral on every unspecified edge is the original spin-bond
tilt. The Gaussian factors are grouped by branch first and then by
center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Window

open MeasureTheory Finset Four.Stream LeeYang Moderate
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate ENNReal

variable {N : ℕ+} {V E : Type} {m : ℕ} {β s Δ a B : ℝ}

variable (G : Graph N V E) (e : E)

def core (a : ℝ) (σ : V → Spin N) (p : Bool) (C : ℂ) :=
  Normal.center G.β (-(phase a p)) (second G e σ p) (first G e σ p) C *
    Complex.exp (-(G.β:ℂ) * Normal.dot 0 (first G e σ p) (second G e σ p))

def leaf (s a : ℝ) (σ : V → Spin N) (C : Bool → ℂ) (i : Arm) (Z : Fin m → ℂ) :=
  Normal.branch s (-(angle a i)) (site G e σ i) (C i.2) (Polar.last Z)

theorem packet_factor (s a : ℝ) (σ : V → Spin N) (x : Sample m) :
    packet G e s a 1 x σ =
      (∏ p, core G e a σ p (x.1 p)) * ∏ i, leaf G e s a σ x.1 i (x.2 i) := by
  rw [packet_one]
  simp only [plane, Fintype.prod_prod_type, Fintype.prod_bool, core, leaf, site, first, second,
    phase, angle, Leaf.corner, Bool.false_eq_true, ite_false, ite_true, neg_zero,
    Bool.true_and, Bool.false_and]
  ring

theorem integral_leaf (hΔ : 0 < Δ) (a : ℝ) (σ : V → Spin N) (C : Bool → ℂ) (i : Arm) :
    (∫ Z, leaf G e (m * Δ) a σ C i Z ∂Polar.law m Δ 0) = 1 := by
  have h : Continuous (Normal.branch (m * Δ) (-(angle a i)) (site G e σ i) (C i.2)) := by
    unfold Normal.branch Normal.dot
    fun_prop
  unfold leaf
  rw [Endpoint.pull (Polar.last_centered m hΔ) h.measurable, Normal.integral_branch (by positivity)]

theorem integral_core (a : ℝ) (σ : V → Spin N) (p : Bool) :
    (∫ C, core G e a σ p C ∂Normal.gauss G.β 0) =
      ratio G.β (phase a p) (first G e σ p) (second G e σ p) := by
  unfold core ratio
  rw [integral_mul_const, Normal.integral_center_left G.pos.le, ← Complex.exp_add]
  congr 1
  ring

theorem unit_scale (i : Arm) : (1 : Arm → ℝ) i ∈ Set.Icc 1 (Real.exp 1) :=
  ⟨le_rfl, Real.one_le_exp zero_le_one⟩

theorem integrable_packet (hΔ : 0 < Δ) (ha : |a| ≤ 1) {L : Arm → ℝ}
    (hL : ∀ i, L i ∈ Set.Icc 1 (Real.exp 1)) (hb : Integrable (bound G.β) (law G.β m Δ))
    (σ : V → Spin N) :
    Integrable (fun x => packet G e (m * Δ) a L x σ) (law G.β m Δ) := by
  refine hb.mono' ?_ (ae_of_all _ fun x => norm_packet G e (by positivity) ha hL x σ)
  exact ((continuous_packet G e _ _ _ m).comp
    (continuous_const.prodMk continuous_id)).aestronglyMeasurable

theorem integral_packet (hΔ : 0 < Δ) (ha : |a| ≤ 1)
    (hb : Integrable (bound G.β) (law G.β m Δ)) (σ : V → Spin N) :
    (∫ x, packet G e (m * Δ) a 1 x σ ∂law G.β m Δ) = original G e a σ := by
  refine (integral_prod _ (integrable_packet G e hΔ ha unit_scale hb σ)).trans ?_
  simp only [packet_factor, integral_const_mul]
  have he (C : Bool → ℂ) :
      (∫ z, ∏ i, leaf G e (m * Δ) a σ C i (z i)
        ∂Measure.pi fun _ : Arm => Polar.law m Δ 0) = 1 := by
    rw [integral_fintype_prod_eq_prod (leaf G e (m * Δ) a σ C)]
    exact prod_eq_one fun i _ => integral_leaf G e hΔ a σ C i
  simp only [he, mul_one]
  rw [integral_fintype_prod_eq_prod (core G e a σ), Fintype.prod_bool, integral_core, integral_core]
  simp only [phase, ite_true, Bool.false_eq_true, ite_false, ratio_zero, mul_one, original]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Window
end
