module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Primitive
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator
import Mathlib.Tactic.Linarith

/-! The sum of local translation differences across a fine cube is
observable on its rim. No size bound on the primitive is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory Reference UniqueCFT.Report
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine group)
open Meet.Reading (Hilbert)
open Meet.Taylor (table logChange loss)
open Meet.Restart.Layer (translate)
open Feedback (summed)
open Real (exp)
open Critical.Cut (box_subset)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : Precision} {p q : Letters A} {hp : ∀ S x, 0 < entries p S x}
    {hq : ∀ S x, 0 < entries q S x} {hh : Homogeneous q}
    {m s n a N I k i j : ℕ} {c d D b M κ : ℝ}
    {f g H : ∀ r, Word A r → ℝ}

section

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

def rimFlow (B : ↥(box 1) → Word A s → ℝ) (a N : ℕ) (x : Word A N) :=
  ∑ v ∈ box a, ∑ u, (placed (B u) N (v+u.val) x - placed (B u) N v x)

theorem boundary_diff (F : Word A s → ℝ) (ha : n+s+1 ≤ a)
    {u : Site} (hu : u ∈ box 1) :
    Outside n (fun x : Word A N =>
      ∑ v ∈ box a, (placed F N (v+u) x - placed F N v x)) := by
  intro x y he
  let Z := fun v => placed F N v x - placed F N v y
  have hz (v) (hv : v ∉ box (n+s)) : Z v = 0 :=
    sub_eq_zero.mpr (placed_outside F hv x y he)
  have h₁ : box (n+s) ⊆ StatisticalMechanics.move u (box a) := by
    intro v hv
    have hi := add_inside (neg_inside hu) hv (by omega : 1+(n+s) ≤ a)
    simpa only [add_neg_cancel_left] using (StatisticalMechanics.mem_move u _).mpr hi
  have h₂ : ∑ v ∈ box a, Z (v+u) = ∑ v ∈ box a, Z v := by
    refine Eq.trans ?_ ((sum_subset h₁ (f := Z) (fun v _ h => hz v h)).symm.trans
      (sum_subset (box_subset (by omega : n+s ≤ a)) (fun v _ h => hz v h)))
    rw [StatisticalMechanics.move,sum_map]
    exact sum_congr rfl fun v _ => congrArg Z (add_comm v u)
  unfold Z at h₂
  simp only [sum_sub_distrib] at h₂ ⊢
  linarith only [h₂]

theorem rimFlow_outside (B : ↥(box 1) → Word A s → ℝ) (ha : n+s+1 ≤ a) :
    Outside n (rimFlow B a N) := by
  intro x y he
  rw [rimFlow,rimFlow,sum_comm,sum_comm (s := box a)]
  exact sum_congr rfl fun u _ => boundary_diff (B u) ha u.property x y he

theorem grouped_bulk (P : Precision) (f : ∀ r, Word A r → ℝ)
    (h : a+s ≤ N) (x : Word A (combine N m)) :
    bulk a (localBlock P m s f) (group A N m x) =
      bulk (combine a m) (trimmed P f s) x := by
  rw [bulk,localBlock,chunk_sum P f h,Equiv.symm_apply_apply]
  rfl

end

theorem expand_bulk (hh : Homogeneous q) (F : Word A s → ℝ) (ha : a+s ≤ N) :
    (Hilbert.tests q).expand (box N) (bulk a F) =
      ∑ v ∈ box a, translate hh v ((Hilbert.tests q).expand (box s) F) := by
  have he : bulk (N := N) a F = ∑ v ∈ box a, placed F N v := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rw [he,← Meet.Correction.expand_apply,map_sum]
  exact sum_congr rfl fun v hv => by
    rw [Meet.Correction.expand_apply,expand_placed hh _ (move_inside hv ha)]

theorem expand_rimFlow (hh : Homogeneous q) (B : ↥(box 1) → Word A s → ℝ)
    (ha : a+s+1 ≤ N) :
    (Hilbert.tests q).expand (box N) (rimFlow B a N) =
      ∑ v ∈ box a, translate hh v (flow hh (fun u => (Hilbert.tests q).expand (box s) (B u))) := by
  have he : rimFlow B a N = ∑ v ∈ box a, ∑ u,
      (placed (B u) N (v+u.val) - placed (B u) N v) := by
    funext x
    simp only [rimFlow,Finset.sum_apply,Pi.sub_apply]
  rw [he,← Meet.Correction.expand_apply,map_sum]
  refine sum_congr rfl fun v hv => ?_
  rw [map_sum,flow,map_sum]
  refine sum_congr rfl fun u _ => ?_
  have hi := add_inside hv u.property (le_refl (a+1))
  rw [map_sub,map_sub,Meet.Correction.expand_apply,Meet.Correction.expand_apply,
    expand_placed hh _ (move_inside hi (by omega)),expand_placed hh _ (move_inside hv (by omega)),
    translate_apply_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
