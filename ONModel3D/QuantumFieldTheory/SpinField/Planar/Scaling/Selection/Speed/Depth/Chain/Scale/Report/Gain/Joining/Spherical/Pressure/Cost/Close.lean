module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Display

/-! The second assembly preserves a support-indexed subspace that contains the mixed packets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost


open Finset Real
open Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Spherical.Projection.Registration
open Spherical.Projection.Carrier
open Acceleration.Scalar
open scoped Classical

variable {κ I J E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ}
    (M : Model F) (z : I → Atlas.Space) (s : ℝ)
    (S : U →L[ℝ] E) (P : N Graph →L[ℝ] U) {b p D : ℝ}
    (k : ℕ) (site : J → Finset I) (t : Finset J)
    (hb : 1 ≤ b) (hp : 0 ≤ p) (hD : 1+‖S‖*‖P‖ ≤ D)

theorem consistent
    (A₀ : Finset I → Submodule ℝ (Common E))
    (h : ∀ x, packet M z s (t.biUnion site) S P x ∈ A₀ (t.biUnion site))
    (ht : t.Nonempty) (x : ↥t → Common E) (hx : ∀ j : t, x j ∈ A₀ (site j.val)) :
    gather M z s S P t site ht x ∈ A₀ (t.biUnion site) := by
  unfold Spherical.Projection.Carrier.gather
  split
  next hs =>
    let j := Classical.choice ht.to_subtype
    have he : t.biUnion site = site j.val := by
      ext i
      refine ⟨fun hi => ?_,fun hi => mem_biUnion.mpr ⟨_,j.property,hi⟩⟩
      obtain ⟨k,hk,hm⟩ := mem_biUnion.mp hi
      exact (congrArg (fun l : t => i ∈ site l.val) (hs.elim ⟨k,hk⟩ j)).mp hm
    exact he.symm ▸ hx j
  exact h _

namespace Display

variable (d : Display M E U I k b p D)

theorem costed_mem (A₀ : Finset I → Submodule ℝ (Common E))
    (h : ∀ i y, packet M d.z d.scale i d.S (d.P i) y ∈ A₀ i)
    (ht : t.Nonempty) (x : ↥t → Common E) (hx : ∀ j : t, x j ∈ A₀ (site j.val)) :
    d.costed site t ht x ∈ A₀ (t.biUnion site) :=
  (A₀ _).smul_mem _ (consistent M d.z d.scale d.S (d.P _) site t A₀ (h _) ht x hx)

end Display

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost
end
