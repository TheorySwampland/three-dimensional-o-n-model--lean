module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Count.Pair
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Drop.Result

/-! Exhaust the real recorded plane and send the cost of exits from
the outer shell to zero, keeping the hole and both heights fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return

open Filter Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi twoPoint)
open NonGaussian.Threshold (axial)
open Equator.Arm.Opening.Guard
open Equator.Window.Bridge (miss)
open Stress.Fixed.Construction.Displacement
open scoped ENNReal Topology

variable {U V : Finset Site} {o p : Site} {r h : ℕ} {z z' : ℤ} {A : ℝ}
    {ν : MeasureTheory.ProbabilityMeasure (SpinConfiguration 2)}

theorem eventually_paired (hν : IsFreeBoundaryState betaChi ν) (hz : 0 < z) (hz' : 0 < z')
    (hU : U ⊆ move o (box r)) (hV : V ⊆ move o (box r))
    (hu : ∀ x ∈ U, x 0 = z) (hv : ∀ y ∈ V, y 0 = -z')
    {J : Finset Site → Finset Site}
    (hJ : ∀ᶠ R : ℕ in atTop, ∀ᶠ Λ in atTop, missing (J Λ) o R ⊆ move p (box h))
    (hA : 0 ≤ A) (hbound : ∀ᶠ m in atTop, ∀ (h0 : (0 : Site) ∈ box m) (b : ↥(box m)),
      b.val 0 = -(z + z') → b.val ∈ box (2 * r) → mass (-z) (2 * h) ⟨0,h0⟩ b ≤ ENNReal.ofReal A)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Λ : Finset Site in atTop,
      (∑ x ∈ U, ∑ y ∈ V, miss ν (J Λ) x y Λ * twoPoint ν (y - x)) ≤
        (↑((4 * r + 1)^2 : ℕ) : ℝ) * ((↑((2 * h + 1)^2 : ℕ) : ℝ) * A) + ε := by
  have htail : Tendsto (fun R => (U.card * V.card : ℝ) * (12 * axial ν R)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (((NonGaussian.Qualification.axial_tendsto_zero hν).const_mul
      (12 : ℝ)).const_mul (U.card * V.card : ℝ))
  obtain ⟨R, hR, hsmall, hlate⟩ :=
    ((eventually_ge_atTop (2 * r)).and ((htail.eventually_le_const hε).and hJ)).exists
  obtain ⟨m, hm, hmass⟩ := ((eventually_ge_atTop (r + R)).and hbound).exists
  filter_upwards [paired hν hz hz' hU hV hu hv hR hm hA hmass, hlate] with Λ hpair hhole
  have hdiam : ∀ u ∈ missing (J Λ) o R, ∀ v ∈ missing (J Λ) o R, u - v ∈ box (2 * h) := by
    intro u hum v hvm
    simpa only [sub_sub_sub_cancel_right, two_mul] using
      Hole.box_sub (Hole.mem_cube.mp (hhole hum)) (Hole.mem_cube.mp (hhole hvm))
  have hcard := height_card hhole (fun x hx => (mem_filter.mp hx).2.1)
  refine (hpair (J Λ) hdiam).trans (add_le_add ?_ hsmall)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hA) (Nat.cast_nonneg _)

/-- The exact finite free record of the zero layer outside the hole. -/
def record (p : Site) (h : ℕ) (Λ : Finset Site) : Finset Site :=
  Λ.filter fun x => x 0 = 0 ∧ x ∉ move p (box h)

theorem record_total (hν : IsFreeBoundaryState betaChi ν) (hz : 0 < z) (hz' : 0 < z')
    (hU : U ⊆ move o (box r)) (hV : V ⊆ move o (box r))
    (hu : ∀ x ∈ U, x 0 = z) (hv : ∀ y ∈ V, y 0 = -z')
    (hA : 0 ≤ A) (hbound : ∀ᶠ m in atTop, ∀ (h0 : (0 : Site) ∈ box m) (b : ↥(box m)),
      b.val 0 = -(z + z') → b.val ∈ box (2 * r) → mass (-z) (2 * h) ⟨0,h0⟩ b ≤ ENNReal.ofReal A)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Λ : Finset Site in atTop,
      (∑ x ∈ U, ∑ y ∈ V, miss ν (record p h Λ) x y Λ * twoPoint ν (y - x)) ≤
        (↑((4 * r + 1)^2 : ℕ) : ℝ) * ((↑((2 * h + 1)^2 : ℕ) : ℝ) * A) + ε := by
  refine eventually_paired (p := p) hν hz hz' hU hV hu hv (Eventually.of_forall fun R => ?_) hA hbound hε
  filter_upwards [eventually_ge_atTop (move o (box R))] with Λ hΛ
  intro x hx
  obtain ⟨hxR, hxz, hxJ⟩ := mem_filter.mp hx
  by_contra hxh
  exact hxJ (mem_filter.mpr ⟨hΛ hxR, hxz, hxh⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return
end
