module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Unit.Separated
import Mathlib.Tactic.Linarith

/-! Bounded plane patches with disjoint closures have separated, fixed
positive-thickness observations on every sufficiently fine lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry.Union

open Filter Metric Set Critical QFTInfra.Foundation
open Recovery.Plane.Footprint (planeLift)
open Recovery (location)
open Recovery.Block.Placement (inside)
open scoped Topology

private theorem lift_continuous : Continuous planeLift := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_const
  · exact Complex.continuous_re
  · exact Complex.continuous_im

private theorem lift_injective : Function.Injective planeLift := by
  intro x y h
  exact Complex.ext (by simpa [planeLift] using congrFun h (1 : Fin 3))
    (by simpa [planeLift] using congrFun h (2 : Fin 3))

def neighborhood (U : Set ℂ) (e : ℝ) : Set (Point 2) :=
  thickening e (planeLift '' closure U)

theorem separate_neighborhoods {U V : Set ℂ} (hu : IsCompact (closure U))
    (hv : IsCompact (closure V)) (hd : Disjoint (closure U) (closure V)) :
    ∃ e > 0, IsCompact (closure (neighborhood U e)) ∧
      Disjoint (closure (neighborhood U e)) (closure (neighborhood V e)) := by
  have hU := hu.image lift_continuous
  have hV := hv.image lift_continuous
  obtain ⟨e,he,h⟩ := (disjoint_image_of_injective lift_injective hd).exists_cthickenings hU hV.isClosed
  refine ⟨e,he,(hU.cthickening (r := e)).of_isClosed_subset isClosed_closure ?_,?_⟩
  · exact closure_thickening_subset_cthickening _ _
  exact h.mono (closure_thickening_subset_cthickening _ _) (closure_thickening_subset_cthickening _ _)

theorem bounded_gap {a : ℕ → Spacing} (ha : Vanishing a) {D E : Set (Point 2)}
    (hb : Bornology.IsBounded D) {d : ℝ} (hd : 0 < d)
    (he : ∀ x ∈ D, ∀ y ∈ E, d ≤ dist x y) :
    Recovery.Block.Distance.Gap (fun n => location (a n) ⁻¹' D) (fun n => location (a n) ⁻¹' E) := by
  obtain ⟨R,hR⟩ := hb.exists_norm_le
  let u : Point 2 := fun _ => -(|R|+1)
  let v : Point 2 := fun _ => |R|+1
  have hw : ∀ j, u j < v j := fun _ => by
    dsimp only [u,v]
    linarith only [abs_nonneg R]
  have hD : D ⊆ inside u v := by
    intro x hx j
    have h := (pi_norm_le_iff_of_nonneg (abs_nonneg R)).mp
      ((hR _ hx).trans (le_abs_self R)) j
    rw [Real.norm_eq_abs,abs_le] at h
    exact ⟨by dsimp only [u]; linarith only [h.1],by dsimp only [v]; linarith only [h.2]⟩
  obtain ⟨e,hu,hv,hrect⟩ := Recovery.Block.Unit.inside ha u v
  obtain ⟨M,n,_,hn⟩ := Recovery.Block.scale ha hw hu hv hd
  refine ⟨M,n,?_⟩
  filter_upwards [hn] with i hi
  obtain ⟨h₁,_,_,_,_,hl,hr,hclear⟩ := hi
  refine ⟨h₁,.inl ?_,fun x hx y hy => (Recovery.Block.Unit.far h₁ hclear
    (Recovery.Block.Unit.physical he (a i) x hx y hy)).le⟩
  intro x hx
  apply Recovery.Block.Unit.subset_box hl hr
  rw [← hrect i]
  exact hD hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry.Union
end
