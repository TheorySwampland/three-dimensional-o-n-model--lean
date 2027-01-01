module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.HeadFusion

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Normal

/-! A nested product agrees with the direct reading when the individual coordinates agree on point masses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q v s b : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a c : Spacing}


open UniqueCFT.Rigidity.Arc (Jet)
open Flow.Slot (point)
open Finset

def tap (t : Values n (Table.Map (Flow.Slot.Local F u))) :
    Values n (Mass F u →L[ℝ] ℝ) := fun i => (N.eval (Flow.Slot.Local F u)).flip (t i)

theorem tap_component (t : Values n (Table.Map (Flow.Slot.Local F u)))
    (x : Mass F u) (i : Index n) :
    component i (scalar (tap t) x) = N.eval _ x (t i) := by
  simp only [component,scalar,tap,map_sum,map_smul,smul_eq_mul,
    Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply,
    mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true,ContinuousLinearMap.flip_apply]

theorem Normal.scalar_eq (η : Wide)
    {f g : (Fin k → Mass F q) → Mass F u} (hf : Normal f) (hg : Normal g)
    {t w : Values n (Table.Map (Flow.Slot.Local F u))}
    (h : ∀ x : Fin k → Flow.Slot.Local F q,
      scalar (tap t) (f (point η ∘ x)) = scalar (tap w) (g (point η ∘ x)))
    (y : Fin k → Mass F q) :
    scalar (tap t) (f y) = scalar (tap w) (g y) := by
  have hi (i : Index n) : N.eval _ (f y) (t i) = N.eval _ (g y) (w i) := by
    refine separate_eq η (hf (t i)) (hg (w i)) (fun x => ?_) y
    rw [← tap_component,← tap_component,h]
  simp only [scalar,tap,ContinuousLinearMap.flip_apply,hi]

theorem singleton_normal :
    Normal (fun x : Fin 1 → Mass F u => x 0) := by
  intro t y i
  refine ⟨t,fun M => ?_⟩
  dsimp only
  rw [Subsingleton.elim i 0,Function.update_self]

theorem normal_gather {D : Finset Site} {f : (Fin D.card → Mass F u) → Mass F u}
    (h : Normal f) (i : Fin (k+1)) : Normal (gather (D := D) f i) := by
  cases i using Fin.cases with
  | zero => exact h
  | succ i => exact singleton_normal


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
