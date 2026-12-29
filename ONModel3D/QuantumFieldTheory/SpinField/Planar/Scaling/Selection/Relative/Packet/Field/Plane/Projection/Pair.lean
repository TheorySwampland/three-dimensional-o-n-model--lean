module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Projection.Operator

/-! The common magnetic observation is fixed under reflection.
Its projection replaces one of two opposite readings without
altering the pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Projection

open MeasureTheory Filter Recovery.Separation.Boundary
open scoped Topology RealInnerProductSpace

variable {Ω : Type*} {U V J : MeasurableSpace Ω}
    [M : MeasurableSpace Ω] {μ : Measure Ω}

variable (h : Markov μ U V J)

theorem shared (x : Space μ) :
    AEStronglyMeasurable[U] (operator μ h.le x) μ ∧
      AEStronglyMeasurable[V] (operator μ h.le x) μ :=
  (h.shared _ (Lp.memLp _)).mp (range h.le x)

theorem factor [IsProbabilityMeasure μ] {x y : Space μ}
    (hx : AEStronglyMeasurable[U] x μ) (hy : AEStronglyMeasurable[V] y μ) :
    ⟪operator μ h.le x,y⟫ = ⟪x,y⟫ := by
  have he := h.factor x y hx hy (Lp.memLp _) (Lp.memLp _)
  calc
    _ = ⟪operator μ h.le x,operator μ h.le y⟫ := by
      rw [real_inner_comm (operator μ h.le y) (operator μ h.le x),inner h.le y (range h.le x),
        real_inner_comm (operator μ h.le x) y]
    _ = ⟪x,y⟫ := by
      rw [L2.inner_def,L2.inner_def]
      simp only [Real.inner_apply]
      exact (integral_congr_ae (((represents h.le x).mul (represents h.le y)).trans he.symm)).trans
        (integral_condExp h.le)

variable {f : Ω → Ω} (hf : MeasurePreserving f μ μ) (hi : Function.Involutive f)
    (ha : @Measurable Ω Ω V U f) (hb : @Measurable Ω Ω U V f)
    (hp : ∀ x : Space μ, AEStronglyMeasurable[U] x μ → 0 ≤ ⟪x,pull hf x⟫)

include hi hb hp in
theorem fixed (x : Space μ) : pull hf (operator μ h.le x) = operator μ h.le x := by
  let z := operator μ h.le x
  let y := z - pull hf z
  obtain ⟨hz,hz'⟩ := shared h x
  have hy : AEStronglyMeasurable[U] y μ :=
    (hz.sub (pull_read hf hb hz')).congr (Lp.coeFn_sub _ _).symm
  have hm : pull hf y = -y := by
    rw [show y = _ from (rfl : y = z - pull hf z),map_sub,undo hf hf hi,neg_sub]
  have hn := hp y hy
  rw [hm,inner_neg_right,real_inner_self_eq_norm_sq] at hn
  have h0 : y = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (neg_nonneg.mp hn) (sq_nonneg _)))
  exact (sub_eq_zero.mp h0).symm

include hi ha hb hp in
theorem twice [IsProbabilityMeasure μ] {x y : Space μ}
    (hx : AEStronglyMeasurable[U] x μ) (hy : AEStronglyMeasurable[U] y μ) :
    ⟪operator μ h.le (x+pull hf x),y⟫ = 2 * ⟪pull hf x,y⟫ := by
  have he := (pull hf).inner_map_map x (operator μ h.le y)
  rw [fixed h hf hi hb hp] at he
  have ht := factor h hy (pull_read hf ha hx)
  rw [real_inner_comm (pull hf x) (operator μ h.le y),real_inner_comm (pull hf x) y] at ht
  rw [symmetric,inner_add_left,← he,ht,two_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Projection
end
