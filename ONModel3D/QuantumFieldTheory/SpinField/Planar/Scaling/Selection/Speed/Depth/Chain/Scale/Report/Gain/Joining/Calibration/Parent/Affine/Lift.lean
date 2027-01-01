module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Atomic

/-! Rigid motions match the unordered output nodes across different dependent layouts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine

open Network Network.Flow
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site point_linear)
open Acceleration
open Calibration.Symmetry
open Support (Space Fiber Layout)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r s : ℝ} {X Y X' Y' : Finset Site}
    {η θ : Wide} {g : Group3} {n m l : ℕ} {P : Fin n → Finset Site}
    {Q : Fin m → Finset Site} {e : Fin n ≃ Fin m}
open Turn (polarity_assemble tested_slot assembled)
open Finset
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Initial.Place (act stack_mem)
open Recovery.Letter.Restart.Symmetry (embed_site point_linear_apply)
open Stress.Fixed.Construction.Mesh.Root (embed)

open QFTInfra.Foundation (Point)
variable {a b : Point 2}
variable {L : Layout F u v r s P X} {R : Layout F u v r s Q Y}

open Function (update update_eq_self update_of_ne update_self)

theorem Fits.lift (h : Fits g a b e L R)
    (hA : 1 ≤ F.protect) (hu : u < 1/2) (S : Finset (Fin n))
    (x : ∀ i, Space F u r (P i)) (y : ∀ j, Space F u r (Q j))
    (hx : ∀ i ∈ S, Twin η g a (x i) (y (e i)))
    (hy : ∀ i ∉ S, Atomic η g a (x i) (y (e i))) :
    Twin η g b (L.product η hA hu x) (R.product η hA hu y) := by
  induction S using Finset.induction_on generalizing x y with
  | empty => exact (h.atomic hA hu x y fun i => hy i (notMem_empty _)).paired
  | @insert i S hi ih =>
    intro T U ht hz hp
    let A := T.comp ((L.product η hA hu).toContinuousLinearMap x i)
    let B := U.comp ((R.product η hA hu).toContinuousLinearMap y (e i))
    have h₁ : Tested A := tested_slot L η hA hu ht x i
    have h₂ : Tested B := tested_slot R η hA hu hz y (e i)
    have he : A (x i) = B (y (e i)) := by
      apply hx i (mem_insert_self ..) A B h₁ h₂
      intro α β hab
      let X₁ := update x i (Support.point η α)
      let Y₁ := update y (e i) (polarity g.2 α.val • Support.point η β)
      have h₃ : ∀ j ∈ S, Twin η g a (X₁ j) (Y₁ (e j)) := by
        intro j hj
        have hn : j ≠ i := ne_of_mem_of_not_mem hj hi
        simpa only [X₁,Y₁,update_of_ne hn,update_of_ne (e.injective.ne hn)] using
          hx j (mem_insert_of_mem hj)
      have h₄ : ∀ j ∉ S, Atomic η g a (X₁ j) (Y₁ (e j)) := by
        intro j hj
        by_cases hn : j = i
        · subst j
          rw [show X₁ i = _ from update_self ..,show Y₁ (e i) = _ from update_self ..]
          exact ⟨α,β,rfl,rfl,hab⟩
        simpa only [X₁,Y₁,update_of_ne hn,update_of_ne (e.injective.ne hn)] using
          hy j (by simp [hn,hj])
      rw [← smul_eq_mul,← map_smul]
      exact ih X₁ Y₁ h₃ h₄ T U ht hz hp
    change T (L.product η hA hu (update x i (x i))) =
      U (R.product η hA hu (update y (e i) (y (e i)))) at he
    rwa [update_eq_self,update_eq_self] at he

theorem Fits.product (h : Fits g a b e L R)
    (hA : 1 ≤ F.protect) (hu : u < 1/2)
    (x : ∀ i, Space F u r (P i)) (y : ∀ j, Space F u r (Q j))
    (hx : ∀ i, Twin η g a (x i) (y (e i))) :
    Twin η g b (L.product η hA hu x) (R.product η hA hu y) :=
  h.lift hA hu univ x y (fun i _ => hx i) (fun i hi => (hi (mem_univ i)).elim)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
end
