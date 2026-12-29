module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Block.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Block.Act

/-! An insertion at fixed digit depth on an arbitrary larger finite register. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Filter MeasureTheory Matrix UniqueCFT.Entropy Loop.Time.Light
open Plane (block Bit)
open Plane.Bridge (Config)
open Entry (head Head observe)
open Recovery.Block.Variation (cell)
open scoped Matrix.Norms.L2Operator

local notation "Pattern" => UniqueCFT.Entropy.Pattern

variable (ν : ProbabilityMeasure Config) {A P : Finset Sweep.Site} {D : Finset Bit}
  {I : Type} [Fintype I] [DecidableEq I]

def insertion (ha : A ⊆ P) (k : ℕ) (a : Head A P k → I) (r : ℝ) :
    Matrix (Pattern (block k P)) (Pattern (block k P)) ℂ :=
  let e := (Mutual.subsetSplit (Plane.block_mono (le_refl k) ha)).symm
  Matrix.reindex e e (controlledClamp (Clamp.kernel ν.toMeasure (head A P k)) a r)

theorem insertion_norm (ha : A ⊆ P) (k : ℕ) (a : Head A P k → I) {r : ℝ} (hr : 0 < r) :
    ‖insertion ν ha k a r‖ ≤ 1 := by
  unfold insertion
  rw [norm_reindex]
  exact controlledClamp_norm_le_one (fun _ _ => div_nonneg measureReal_nonneg measureReal_nonneg) a hr

theorem joint_digits (ha : A ⊆ P) {k : ℕ} (hp : block k P ⊆ D) (w : Pattern D) :
    let e := regionCoordinates (Plane.block_mono (le_refl k) ha) hp
    Clamp.joint ν.toMeasure (head A P k) (observe (D \ block k P))
      (e w).1 (e w).2 = UniqueCFT.Entropy.weight (Plane.data ν) w := by
  let e := regionCoordinates (Plane.block_mono (le_refl k) ha) hp
  have hread (σ : Config) : e (observe D σ) = (head A P k σ,observe (D \ block k P) σ) := rfl
  change Clamp.joint ν.toMeasure (head A P k) (observe (D \ block k P))
    (e w).1 (e w).2 = UniqueCFT.Entropy.weight (Plane.data ν) w
  rw [Clamp.joint,Matrix.of_apply,UniqueCFT.Entropy.weight,Plane.data,ProbabilityMeasure.toMeasure_map,
    measureReal_def,measureReal_def,Measure.map_apply Plane.measurable_word (measurableSet_cylinder w)]
  congr 2
  ext σ
  change (head A P k σ = (e w).1 ∧ observe (D \ block k P) σ = (e w).2) ↔ observe D σ = w
  rw [← e.injective.eq_iff,hread]
  simp only [Prod.ext_iff]

theorem insertion_vacuum (ha : A ⊆ P) {k : ℕ} (hp : block k P ⊆ D)
    (a : Head A P k → I) {r : ℝ} (hr : 0 < r) :
    ‖vacuumAt ν D - Wave.onRegion hp (insertion ν ha k a r) (vacuumAt ν D)‖ ^ 2 ≤
      Entry.left ν.toMeasure (head A P k) (observe (D \ block k P)) (Label.tag a) +
        r * Fintype.card I := by
  let hs := Plane.block_mono (le_refl k) ha
  let p := Clamp.joint ν.toMeasure (head A P k) (observe (D \ block k P))
  have hw (w : Pattern D) : vacuumAt ν D w =
      (Real.sqrt (p (regionCoordinates hs hp w).1 (regionCoordinates hs hp w).2) : ℂ) := by
    change (Real.sqrt (UniqueCFT.Entropy.weight (Plane.data ν) w) : ℂ) = _
    rw [← joint_digits ν ha hp w]
  unfold insertion
  rw [onRegion_action_norm hs hp _ p hw,controlledClamp_action_sq]
  exact Clamp.observed ν (Entry.measurable_head _ _ _) (Entry.measurable_observe _) a hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
