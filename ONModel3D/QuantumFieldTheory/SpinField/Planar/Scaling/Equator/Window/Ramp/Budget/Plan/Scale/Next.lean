module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Append
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Total
import Mathlib.Tactic.Ring

/-! Average the next magnetic fee over all remaining blocks. The
integrated prediction on the prefix does not depend on any of their
positions. The selection of a low-cost block is made only after
averaging over the full experiment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid.MagneticPrice

open Finset MeasureTheory Scale NonGaussian
open Trial.Magnetic (Tag)

variable {ν : State} {R : ℕ} {N : ℝ} {t : Grid ν R N} {U V : Finset Site}
    {F : Finset Tag → ℝ} {E A : ℝ} (p : t.MagneticPrice U V F E A)
    {S T : Finset ↥(t.B U)}

theorem fee_sum (S T : Finset ↥(t.B U)) (ω : t.Ω U) (z : t.Stops U) :
    (∑ b ∈ T, p.fee S ω z b) / (T.card:ℝ) =
      ∑ x ∈ V, p.H (t.record U ω z S) x * t.pending T x ω := by
  unfold fee pending
  rw [sum_comm,sum_div]
  conv_rhs =>
    simp only [mul_sum]
    rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum,sum_comm,mul_sum,sum_div]
  apply sum_congr rfl
  intro x _
  rw [← mul_sum]
  ring

theorem average_fee (hst : Disjoint S T) :
    (∑ b ∈ T, ∫ ω, ∫ z, p.fee S ω z b ∂t.exits U ∂(t.law U).toMeasure) / (T.card:ℝ) ≤
      512000 * A * ((T.card:ℝ)⁻¹ * factor ν R t.r N t.α t.J t.f) := by
  let H (x : Site) (ω : t.Ω U) := ∫ z, p.H (t.record U ω z S) x ∂t.exits U
  have hh (x : Site) (_ : x ∈ V) : Unseen t.k T (H x) := by
    intro b hb ω q
    unfold H
    simp_rw [t.record_redraw (disjoint_right.mp hst hb)]
  have hp (x : Site) (hx : x ∈ V) (ω : t.Ω U) : 0 ≤ H x ω :=
    integral_nonneg fun z => p.nonneg _ (p.record_inside ω z S) x hx
  have ht : (∑ x ∈ V, ∫ ω, H x ω ∂(t.law U).toMeasure) ≤
      A * (boxSum ν R / precision t.α ν R t.r) := by
    rw [← integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    have h (ω : t.Ω U) :
        ∑ x ∈ V, H x ω ≤ A * (boxSum ν R / precision t.α ν R t.r) := by
      unfold H
      rw [← integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
      exact (integral_mono Integrable.of_finite Integrable.of_finite
        (fun z => p.budget _ (p.record_inside ω z S))).trans_eq (by simp)
    exact (integral_mono Integrable.of_finite Integrable.of_finite h).trans_eq (by simp)
  refine le_trans (le_of_eq ?_) (t.next_price T V H hh hp ht)
  rw [← integral_finsetSum _ (fun _ _ => Integrable.of_finite),← integral_div,
    ← integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  apply integral_congr_ae
  refine ae_of_all _ fun ω => ?_
  dsimp only
  rw [← integral_finsetSum _ (fun _ _ => Integrable.of_finite),← integral_div]
  simp_rw [p.fee_sum]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  exact sum_congr rfl fun x _ => integral_mul_const _ _

include p in
theorem choose (hst : Disjoint S T) (hne : T.Nonempty) :
    ∃ b ∈ T, t.readPrice U F (insert b S) ≤ t.readPrice U F S + E +
      512000 * A * ((T.card:ℝ)⁻¹ * factor ν R t.r N t.α t.J t.f) := by
  have ht := (div_le_iff₀ (Nat.cast_pos.mpr hne.card_pos : 0 < (T.card:ℝ))).mp (p.average_fee hst)
  rw [mul_comm _ (T.card:ℝ),← nsmul_eq_mul,← sum_const] at ht
  obtain ⟨b,hb,h⟩ := exists_le_of_sum_le hne ht
  exact ⟨b,hb,(p.append (disjoint_right.mp hst hb)).trans (add_le_add le_rfl h)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid.MagneticPrice
