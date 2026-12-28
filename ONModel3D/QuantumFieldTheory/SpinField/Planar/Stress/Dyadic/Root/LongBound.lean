module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.ShortBound

/-! The error from a larger diameter test is charged only on the
larger posterior. The short-tuple error uses the smaller index set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

namespace Trim

variable {I J : Type} [Fintype I] [Fintype J] {T : Grid.Table I} {U : Grid.Table J}
    {e : J ↪ I} {L M E F : ℝ} {ν : Grid.Law}

theorem long_root (p : Part) (hT : IntegrableTable ν T)
    (hc : T.pos T.root = 0) (hM : 1 ≤ M) (hle : L ≤ M) (hF : 0 ≤ F)
    (h₂ : Chain.LongBound T ν L 2 F) (h₃ : Chain.LongBound T ν L 3 F) :
    (∫ σ, |Grid.root ν M p T σ - Grid.root ν L p T σ| ∂ν.toMeasure) ≤
      4096 * M ^ 3 * ((Chain.tupleCount I 2 + Chain.tupleCount I 3) * F) := by
  obtain ⟨hi,hi'⟩ := h₂.integral hF
  obtain ⟨hj,hj'⟩ := h₃.integral hF
  have hp : 0 ≤ M := zero_le_one.trans hM
  have hd := ((hT.strain M p).sub (hT.strain L p)).abs
  refine (root_dist (Function.Embedding.refl I) hT hT L M p).trans ?_
  refine (integral_mono hd ((hi.add hj).const_mul (4096 * M ^ 3)) ?_).trans ?_
  · intro x
    simp only [Pi.sub_apply,Pi.add_apply,Grid.strain]
    rw [add_sub_add_comm,mul_add]
    exact (abs_add_le _ _).trans
      (add_le_add (long_le ν p hc hM hle _ 2) (long_le ν p hc hM hle _ 3))
  · simp only [Pi.add_apply]
    rw [integral_const_mul,integral_add hi hj,add_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add hi' hj') (by positivity)

theorem root_le (h : Trim T U e L) (p : Part) (hT : IntegrableTable ν T)
    (hU : IntegrableTable ν U) (hc : T.pos T.root = 0) (hL : 1 ≤ L) (hle : L ≤ M)
    (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hs₂ : ShortBound T U e ν L 2 E) (hs₃ : ShortBound T U e ν L 3 E)
    (hl₂ : Chain.LongBound T ν L 2 F) (hl₃ : Chain.LongBound T ν L 3 F) :
    (∫ σ, |Grid.root ν M p T σ - Grid.root ν L p U σ| ∂ν.toMeasure) ≤
      4096 * M ^ 3 * ((Chain.tupleCount I 2 + Chain.tupleCount I 3) * F) +
      4096 * L ^ 3 * ((Chain.tupleCount J 2 + Chain.tupleCount J 3) * E) := by
  have hx := hT.root M p
  have hy := hT.root L p
  have hz := hU.root L p
  refine (integral_mono (hx.sub hz).abs ((hx.sub hy).abs.add (hy.sub hz).abs) ?_).trans ?_
  · intro σ
    exact abs_sub_le _ _ _
  · simp only [Pi.add_apply]
    rw [integral_add (hx.sub hy).abs (hy.sub hz).abs]
    exact add_le_add (long_root p hT hc (hL.trans hle) hle hF hl₂ hl₃)
      (h.short_root p hT hU hc hL hE hs₂ hs₃)

end Trim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
