module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Place.Align
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Step.Direct
import Mathlib.Tactic.FieldSimp

/-! A partial choice of enlarged sites interpolates between the
compressed update and the direct private product. Adjacent choices
change just one scale and leave every other center and scale fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Step

open Network Network.Flow Finset
open Slot (Mass)
open Report (Active Mode site tile grow)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Frame κ}
    {u Δ σ : ℝ} {m : ℕ}
    (S : Report.Step F u Δ σ m A Θ) (s : Active m S.r) (j : Fin s.val.card → Mode A)


def mask (E : Finset (Fin s.val.card)) (i : (Fin s.val.card)) := if i ∈ E then grow (j i) else false

def stage (E : Finset (Fin s.val.card)) :=
  S.region.layout s.val (mem_powerset.mp s.property) (mask S s j E)

def level (E : Finset (Fin s.val.card)) (i : (Fin s.val.card)) :=
  S.grading.select s.val (site s.val i) (mask S s j E i)

theorem all_stage : stage S s j univ = S.layout s j := by
  rw [stage,show mask S s j univ = fun i => grow (j i) from funext fun _ => by simp [mask]]
  rfl

theorem empty_stage : stage S s j ∅ = layout S s := by
  rw [stage,show mask S s j ∅ = fun _ => false from funext fun _ => by simp [mask]]
  rfl

theorem all_level (i : (Fin s.val.card)) : level S s j univ i = S.depth s j i := by
  simp [level,mask,Report.Step.depth]

theorem empty_level (i : (Fin s.val.card)) : level S s j ∅ i = 0 := by
  simp [level,mask,Report.Grading.select]

variable {E : Finset (Fin s.val.card)} {i : (Fin s.val.card)}

theorem inactive (hi : i ∉ E) : level S s j E i = 0 := by
  simp [level,mask,hi,Report.Grading.select]

theorem unchanged (E : Finset (Fin s.val.card)) {l : (Fin s.val.card)} (hl : l ≠ i) :
    level S s j (insert i E) l = level S s j E l := by
  simp [level,mask,hl]

theorem aligned (hi : i ∉ E) :
    Place.Align (stage S s j (insert i E)) (stage S s j E) i
      (level S s j (insert i E) i) := by
  refine ⟨rfl,fun l hl => ?_,?_⟩
  · change tile F m (level S s j E l) = tile F m (level S s j (insert i E) l)
    rw [unchanged S s j E hl]
  let n := level S s j (insert i E) i
  change tile F m (level S s j E i) = tile F m n * Slot.scale F n
  rw [inactive S s j hi]
  apply Subtype.ext
  rw [Report.tile_zero,spacing_mul,Slot.scale_val]
  change _ = F.ratio.val^n / (width m:ℝ) * (F.ratio.val^n)⁻¹
  have hw := Report.mesh_pos m
  have hb := pow_pos F.ratio.property n
  field_simp

theorem trivial_stage (hi : i ∉ E) (hz : level S s j (insert i E) i = 0) :
    stage S s j (insert i E) = stage S s j E := by
  have h (l : (Fin s.val.card)) : level S s j (insert i E) l = level S s j E l := by
    by_cases he : l = i
    · subst l
      exact hz.trans (inactive S s j hi).symm
    exact unchanged S s j E he
  have hl {n : ℕ} (A B : Placement.Layout F u u n) (hc : A.center = B.center)
      (hd : A.scale = B.scale) : A = B := by
    cases A
    cases B
    cases hc
    cases hd
    rfl
  exact hl _ _ rfl (funext fun l => congrArg (tile F m) (h l))

theorem active_color (E : Finset (Fin s.val.card)) (hz : level S s j (insert i E) i ≠ 0) :
    ∃ c, j i = .inl c := by
  cases he : j i with
  | inl c => exact ⟨c,rfl⟩
  | inr a => simp [level,mask,he,grow,Report.Grading.select] at hz

theorem opened (hR : 1 ≤ S.clearance) (E : Finset (Fin s.val.card)) (hz : level S s j E i ≠ 0) :
    Place.Open (stage S s j E) i :=
  Place.opened S.region hR s.val (mem_powerset.mp s.property) _ i hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Step
end
