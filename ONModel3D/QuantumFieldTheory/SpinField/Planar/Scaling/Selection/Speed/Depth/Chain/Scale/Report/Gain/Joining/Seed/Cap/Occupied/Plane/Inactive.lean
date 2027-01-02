module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Station

/-! Extend the support test from atomic slots while keeping every inactive station exactly vacant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Network Network.Flow Spherical
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested Separate)
open Letter.Period.Magnetic.Initial.Place (blank stack_mem)
open Letter.Period.Magnetic.Placement (Layout inside_place)
open Mixed (Graph)
open Slot (Mass Local point scale)
open Pressure.Convolution (Carried)
open Finset
open QFTInfra.Foundation (Point)
open Recovery.Layer.Match
open scoped Classical

variable {κ : Type} {F G : Frame κ} {o : F.Tables} {l : Grade.Gain F o}
    {b u : ℝ} {M : Projection.Registration.Model F} {θ : Wide}
    {k n N₀ : ℕ} {V X : Finset Site}

theorem inactive {f : (Fin k → Mass G u) → ℝ} (hf : Separate f)
    (S : Finset (Fin k)) (θ : Wide)
    (ha : ∀ x : Fin k → Local G u, (∀ j ∉ S, x j = blank G u) → f (point θ ∘ x) = 0)
    (Y : Fin k → Mass G u) (hY : ∀ j ∉ S, Y j = point θ (blank G u)) :
    f Y = 0 := by
  have hh (A : Finset (Fin k)) (hA : A ⊆ S) (Z : Fin k → Mass G u)
      (hZ : ∀ j ∉ A, ∃ x, Z j = point θ x ∧ (j ∉ S → x = blank G u)) : f Z = 0 := by
    induction A using Finset.induction_on generalizing Z with
    | empty =>
      choose x hx hv using fun j => hZ j (notMem_empty _)
      rw [funext hx]
      exact ha x hv
    | @insert i A hi ih =>
      have ht : Tested (fun _ : Mass G u => (0:ℝ)) := ⟨0,fun _ => (map_zero _).symm⟩
      have he := (hf Z i).ext_point θ ht
      have h₁ : A ⊆ S := (subset_insert _ _).trans hA
      have h₂ : i ∈ S := hA (mem_insert_self _ _)
      have hu (w : Local G u) : f (Function.update Z i (point θ w)) = 0 := by
        refine ih h₁ _ fun j hj => ?_
        by_cases hji : j = i
        · subst j
          exact ⟨w,Function.update_self ..,fun h => (h h₂).elim⟩
        rw [Function.update_of_ne hji]
        exact hZ j (by simp [hji,hj])
      simpa only [Function.update_eq_self] using congrFun (he hu) (Z i)
  exact hh S (Subset.refl _) Y fun j hj => ⟨_,hY j hj,fun _ => rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
