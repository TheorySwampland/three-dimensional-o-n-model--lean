module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Pass.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Pass.Test
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The whole centered exterior quarter vector shrinks, not just
its pairing against operators in a fixed norm ball. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Pass

open Critical Set Metric
open Level.Even.Sign (antipode)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra (anti)
open Cap.Scalar (generated)
open scoped InnerProductSpace Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2} {c Δ : ℝ} {k : Keeps Q antipode} {d : Scalar.Law Q c Δ}
    {M : Set ℂ → VonNeumannAlgebra H} {Ω : H} {U : Motion H} {S : Set H}
    {p : ℂ} {A Y : H →L[ℂ] H} {q R s : ℝ}

theorem shrink (g : Scalar.Path M Ω U S d k p R q) (m : Seamless M)
    (hΩ : ‖Ω‖ = 1) (hu : U Ω = Ω) (hm : ∀ E, conjugate U (M E) = M E)
    (hs : s ∈ Ioc (0:ℝ) 1) (hr : 0 < R) (hy : Y ∈ (M (ball p R)).commutant)
    (hx : ‖Y Ω‖ = 1) (hz : star Y (Y Ω) ∈ generated S)
    (u : Cyclic (M (ball p (s*R))) Ω)
    (v : Cyclic (M (ball p (s*R))).commutant Ω) :
    ‖Gap.average u v U Y‖ ≤ ‖Gap.average g.base.cyclic g.base.dual U Y‖ * s^q := by
  have hi : M (ball p (s*R)) ≤ M (ball p R) :=
    m.planar.isotone (ball_subset_ball (mul_le_of_le_one_left hr.le hs.2))
  have hy' := anti hi hy
  have ha := Scalar.angles g.base.angular c
  rw [← g.base.sector] at hz
  have hb := ha.preparation (hm _) hu g.contains hy hx hz
  obtain ⟨B,hB,he⟩ := average u v hy' (hm _)
  have ht := reading g m hs hr hb hB u v
  rw [← (Gap.averaged g.base.cyclic g.base.dual hy hx hΩ U hu (hm _)).2 B (hi hB),
    (Gap.averaged u v hy' hx hΩ U hu (hm _)).2 B hB,he] at ht
  let z := Gap.average u v U Y
  have hl := (Complex.abs_re_le_norm _).trans ht
  rw [show (⟪z,z⟫_ℂ).re = ‖z‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) _,
    abs_of_nonneg (sq_nonneg _),sq] at hl
  rcases (norm_nonneg z).eq_or_lt with h|h
  · have ht := hs.1
    change ‖z‖ ≤ _
    rw [← h]
    positivity
  exact (mul_le_mul_iff_right₀ h).mp hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Pass
