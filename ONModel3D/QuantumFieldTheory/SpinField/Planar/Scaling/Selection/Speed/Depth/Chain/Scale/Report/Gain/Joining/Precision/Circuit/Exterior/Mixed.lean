module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior.Separation

/-! Extend point identities through separately tested products whose slots have different supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior

open Network Network.Flow Finset Acceleration Calibration
open Slot (Room Mass scale)
open Letter.Period.Magnetic
open Initial.Place (Valid Invariant act)
open Initial (Tested)
open Placement (shift center_shift last_shift hole_shift)
open Mark.Tree (nodes mem_nodes nodes_join)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Layout)
open Symmetry.Cube (Away Cover probe)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r s γ : ℝ} {η : Wide} {o : F.Tables}
    {X Y : Finset Site} {O : Family}
open Function (update update_self update_of_ne update_eq_self)
variable {I : Type} [Fintype I] [DecidableEq I] {P : I → Finset Site}
    {f g : (∀ i, Space F u r (P i)) → ℝ}

def Separate (f : (∀ i, Space F u r (P i)) → ℝ) :=
  ∀ x i, Tested (fun b => f (update x i b))

omit [Fintype I] in
theorem mixed (η : Wide) (S : Finset I)
    (hf : ∀ x i, i ∈ S → Tested (fun b => f (update x i b)))
    (hg : ∀ x i, i ∈ S → Tested (fun b => g (update x i b)))
    (he : ∀ x, (∀ i ∈ S, ∃ w, x i = Support.point η w) → f x = g x) :
    f = g := by
  have eq (R : Finset I) (hR : R ⊆ S) (x : ∀ i, Space F u r (P i))
      (hx : ∀ i ∈ S, i ∉ R → ∃ w, x i = Support.point η w) : f x = g x := by
    induction R using Finset.induction_on generalizing x with
    | empty => exact he x (fun i hi => hx i hi (notMem_empty _))
    | @insert i R hi ih =>
      have hw := hR (mem_insert_self i R)
      have ht := Parent.on_points η (hf x i hw) (hg x i hw)
      have hp (w : Fiber F u r (P i)) :
          f (update x i (Support.point η w)) = g (update x i (Support.point η w)) := by
        refine ih ((subset_insert _ _).trans hR) _ fun j hj hj' => ?_
        by_cases hj₀ : j = i
        · subst j
          exact ⟨w,update_self ..⟩
        rw [update_of_ne hj₀]
        exact hx j hj (by simp only [mem_insert,hj₀,false_or,hj',not_false_eq_true])
      simpa only [update_eq_self] using congrFun (ht hp) (x i)
  exact funext fun x => eq S (Subset.refl _) x fun i hi hn => (hn hi).elim

theorem Separate.agree (η : Wide) (hf : Separate f) (hg : Separate g)
    (he : ∀ x : ∀ i, Fiber F u r (P i),
      f (fun i => Support.point η (x i)) = g (fun i => Support.point η (x i))) :
    f = g := by
  refine mixed η univ (fun x i _ => hf x i) (fun x i _ => hg x i) ?_
  intro x hx
  choose w hw using fun i => hx i (mem_univ _)
  rw [funext hw]
  exact he w

theorem Separate.swap (η : Wide) (hf : Separate f) (i : I)
    (a b : Space F u r (P i))
    (he : ∀ x : ∀ j, Fiber F u r (P j),
      f (update (fun j => Support.point η (x j)) i a) =
        f (update (fun j => Support.point η (x j)) i b))
    (x : ∀ j, Space F u r (P j)) :
    f (update x i a) = f (update x i b) := by
  have ht (c : Space F u r (P i)) (y : ∀ j, Space F u r (P j)) (j : I) (hj : j ∈ univ.erase i) :
      Tested (fun z => f (update (update y j z) i c)) := by
    have hji := (mem_erase.mp hj).1
    simp only [Function.update_comm hji]
    exact hf _ _
  refine congrFun (mixed η (univ.erase i) (f := fun y => f (update y i a))
    (g := fun y => f (update y i b)) (ht a) (ht b) ?_) x
  intro y hy
  have h (j : I) : ∃ z, update y i (Support.point η (Support.unit F u r (P i))) j =
      Support.point η z := by
    by_cases hj : j = i
    · subst j
      exact ⟨_,update_self ..⟩
    rw [update_of_ne hj]
    exact hy j (mem_erase.mpr ⟨hj,mem_univ _⟩)
  choose w hw using h
  simpa only [← funext hw,Function.update_idem] using he w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior
end
