module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Interpolation.Charge

/-! The physical stream of each of the two experiments has a
common fourth-order difference bound and an empty outer collar. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation

open Critical Filter Finset QFTInfra.Foundation
open Ward.Detector (point)
open scoped Topology ContDiff

open Ward.Stream (physical soft)
open Ward.Cubic (Regular)

variable {n m H R r : ℕ} {a b : Spacing} {u h : ℝ}

theorem word_regular {x : Fin n → Site}
    (t : Sizes a u h m) (p : Layout m H (horizon a u) x)
    (hr : 3*r ≤ m) (hl : u^3/4 < a.val*r) (hab : a.val ≤ b.val) (hba : b.val ≤ 2*a.val)
    (i j : Fin 3) :
    let F := physical b (soft r (Ward.Stream.word b H x))
    Regular b (charge n * u^(-13:ℝ)) 4 (F i j) ∧
      ∀ y ∉ box (3*horizon a u/4), F i j y = 0 :=
  ⟨Input.charge t hab hba hl (word_input b p i j),word_outer b p hr i j⟩

theorem pair_regular {x : Fin 2 → Site}
    (t : Sizes a u h m) (p : Layout m H (horizon a u) x) (ho : 8*R ≤ horizon a u)
    (hr : 3*r ≤ m) (hl : u^3/4 < a.val*r) (hab : a.val ≤ b.val) (hba : b.val ≤ 2*a.val)
    (i j : Fin 3) :
    let F := physical b (soft r (Ward.pairPotential b R H x))
    Regular b (charge 2 * u^(-13:ℝ)) 4 (F i j) ∧
      ∀ y ∉ box (3*horizon a u/4), F i j y = 0 :=
  ⟨Input.charge t hab hba hl (pair_input b p ho i j),pair_outer b p ho hr i j⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation
end
