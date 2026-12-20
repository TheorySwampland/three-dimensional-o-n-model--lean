module

public import ONModel3D.StatisticalMechanics.Directional.Cover
public import ONModel3D.StatisticalMechanics.Directional.Direction
import ONModel3D.StatisticalMechanics.BondTransform
import Mathlib.Data.Fintype.Order

/-! The positive minimum record mass in ising-ii/random.md, lines 62–73,
equation (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional.Cover

open MeasureTheory

variable {N : ℕ+} {δ : ℝ} (C : Cover N δ)

def minMass : ℝ :=
  ⨅ p : Dir N × ↥C.points, ∫ s, C.q (dir p.1) p.2 s ∂sphereLaw N

theorem minMass_pos : 0 < C.minMass := by
  have : Nonempty ↥C.points := C.nonempty.coe_sort
  have : Nonempty (Dir N) := ⟨.inr (fun _ => false)⟩
  unfold minMass
  refine Finite.lt_ciInf_iff.mpr fun p => ?_
  have hc := C.continuous (dir p.1) p.2
  exact integral_pos_of_integrable_nonneg_ne_zero hc
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
    (C.nonneg _ _) (C.center _ _).ne'

theorem minMass_le (a : Dir N) (i : ↥C.points) :
    C.minMass ≤ ∫ s, C.q (dir a) i s ∂sphereLaw N :=
  Finite.ciInf_le (fun p : Dir N × ↥C.points => ∫ s, C.q (dir p.1) p.2 s ∂sphereLaw N) (a,i)

theorem card_pos : 0 < (Fintype.card ↥C.points : ℝ) :=
  Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr C.nonempty.coe_sort)

end QFTModel.ONModel3D.StatisticalMechanics.Directional.Cover
end
end
