module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Flow
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Entire ordered heat coefficients on each layer, with a common strip bound
and their ultraproduct limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Crossing

open Filter Complex
open Light.Ultra
open scoped Topology

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]

def rawPlus (D : Flow E) (X Y : operators E) (x y : sections E) (s : ℝ) (i : ι) (z : ℂ) : ℂ :=
  inner ℂ (x.val i)
    (D.T i (((s : ℂ)-z)*I) (X.val i (D.T i (z*I) (Y.val i (D.T i ((s : ℂ)*I) (y.val i))))))

/-- The reversed order evaluates the physical minus coefficient at the reflected parameter. -/
def rawMinus (D : Flow E) (X Y : operators E) (x y : sections E) (s : ℝ) (i : ι) (z : ℂ) : ℂ :=
  inner ℂ (x.val i)
    (D.T i ((s : ℂ)*I) (Y.val i (D.T i (z*I) (X.val i (D.T i (((s : ℂ)-z)*I) (y.val i))))))

theorem rawPlus_entire (D : Flow E) (X Y : operators E) (x y : sections E) (s : ℝ) (i : ι) :
    Differentiable ℂ (rawPlus D X Y x y s i) := by
  have hhead := (D.entire i).comp
    (((differentiable_const (s : ℂ)).sub differentiable_id).mul_const I)
  have hmid := (D.entire i).comp (differentiable_id.mul_const I)
  exact (innerSL ℂ (x.val i)).differentiable.comp
    (hhead.clm_apply ((X.val i).differentiable.comp (hmid.clm_apply (differentiable_const _))))

theorem rawMinus_entire (D : Flow E) (X Y : operators E) (x y : sections E) (s : ℝ) (i : ι) :
    Differentiable ℂ (rawMinus D X Y x y s i) := by
  have htail := (D.entire i).comp
    (((differentiable_const (s : ℂ)).sub differentiable_id).mul_const I)
  have hmid := (D.entire i).comp (differentiable_id.mul_const I)
  exact (innerSL ℂ (x.val i)).differentiable.comp ((D.T i ((s : ℂ)*I)).differentiable.comp
    ((Y.val i).differentiable.comp
      (hmid.clm_apply ((X.val i).differentiable.comp (htail.clm_apply (differentiable_const _))))))

private theorem heat_im_bounds {s : ℝ} {z : ℂ} (hz : 0 ≤ z.re) (hs : z.re ≤ s) :
    0 ≤ (((s : ℂ)-z)*I).im ∧ 0 ≤ (z*I).im ∧ 0 ≤ ((s : ℂ)*I).im := by
  simpa using And.intro (sub_nonneg.mpr hs) (And.intro hz (hz.trans hs))

private theorem norm_ordered_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B L M R : H →L[ℂ] H) (hL : ‖L‖ ≤ 1) (hM : ‖M‖ ≤ 1) (hR : ‖R‖ ≤ 1) (x y : H) :
    ‖inner ℂ x (L (A (M (B (R y)))))‖ ≤ ‖x‖ * (‖A‖ * (‖B‖ * ‖y‖)) := by
  have hcontract (T : H →L[ℂ] H) (ht : ‖T‖ ≤ 1) (v : H) : ‖T v‖ ≤ ‖v‖ :=
    (T.le_of_opNorm_le ht v).trans_eq (one_mul _)
  have hinner : ‖B (R y)‖ ≤ ‖B‖ * ‖y‖ :=
    (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hcontract R hR y) (norm_nonneg _))
  have houter : ‖A (M (B (R y)))‖ ≤ ‖A‖ * (‖B‖ * ‖y‖) :=
    (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((hcontract M hM (B (R y))).trans hinner) (norm_nonneg _))
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    ((hcontract L hL _).trans houter) (norm_nonneg _))

theorem raw_bound (D : Flow E) (X Y : operators E) (x y : sections E) :
    ∃ B : ℝ, 0 < B ∧ ∀ (s : ℝ) (i : ι) (z : ℂ), 0 ≤ z.re → z.re ≤ s →
      ‖rawPlus D X Y x y s i z‖ ≤ B ∧ ‖rawMinus D X Y x y s i z‖ ≤ B := by
  obtain ⟨bX,hX⟩ := X.property
  obtain ⟨bY,hY⟩ := Y.property
  obtain ⟨bx,hx⟩ := x.property
  obtain ⟨by',hy⟩ := y.property
  let C := |bx| * (|bX| * (|bY| * |by'|))
  have hc : 0 ≤ C := mul_nonneg (abs_nonneg _)
    (mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
  refine ⟨C+1,add_pos_of_nonneg_of_pos hc one_pos,?_⟩
  intro s i z hz hs
  obtain ⟨hhead,hmid,htail⟩ := heat_im_bounds hz hs
  have hcap : ‖x.val i‖ * (‖X.val i‖ * (‖Y.val i‖ * ‖y.val i‖)) ≤ C := by
    dsimp only [C]
    gcongr
    · exact (hx i).trans (le_abs_self _)
    · exact (hX i).trans (le_abs_self _)
    · exact (hY i).trans (le_abs_self _)
    · exact (hy i).trans (le_abs_self _)
  have hcap' : ‖x.val i‖ * (‖Y.val i‖ * (‖X.val i‖ * ‖y.val i‖)) ≤ C := by
    rw [mul_left_comm ‖Y.val i‖ ‖X.val i‖]
    exact hcap
  have hp := norm_ordered_le (X.val i) (Y.val i) _ _ _
    (D.bound i _ hhead) (D.bound i _ hmid) (D.bound i _ htail) (x.val i) (y.val i)
  have hm := norm_ordered_le (Y.val i) (X.val i) _ _ _
    (D.bound i _ htail) (D.bound i _ hmid) (D.bound i _ hhead) (x.val i) (y.val i)
  exact ⟨(hp.trans hcap).trans (le_add_of_nonneg_right zero_le_one),
    (hm.trans hcap').trans (le_add_of_nonneg_right zero_le_one)⟩

theorem rawPlus_tendsto (D : Flow E) (U : Ultrafilter ι) (X Y : operators E) (x y : sections E)
    {s : ℝ} {z : ℂ} (hz : 0 ≤ z.re) (hs : z.re ≤ s) :
    Tendsto (fun i => rawPlus D X Y x y s i z) U
      (𝓝 (inner ℂ (vector U x) (D.evolution U (((s : ℂ)-z)*I)
        (operator U X (D.evolution U (z*I) (operator U Y (D.evolution U ((s : ℂ)*I) (vector U y)))))))) := by
  obtain ⟨hhead,hmid,htail⟩ := heat_im_bounds hz hs
  simp only [D.evolution_vector,operator_vector]
  refine (inner_vector U x _).congr fun i => ?_
  simp only [act_apply,D.time_apply hhead,D.time_apply hmid,D.time_apply htail,rawPlus]

theorem rawMinus_tendsto (D : Flow E) (U : Ultrafilter ι) (X Y : operators E) (x y : sections E)
    {s : ℝ} {z : ℂ} (hz : 0 ≤ z.re) (hs : z.re ≤ s) :
    Tendsto (fun i => rawMinus D X Y x y s i z) U
      (𝓝 (inner ℂ (vector U x) (D.evolution U ((s : ℂ)*I)
        (operator U Y (D.evolution U (z*I) (operator U X (D.evolution U (((s : ℂ)-z)*I) (vector U y)))))))) := by
  obtain ⟨hhead,hmid,htail⟩ := heat_im_bounds hz hs
  simp only [D.evolution_vector,operator_vector]
  refine (inner_vector U x _).congr fun i => ?_
  simp only [act_apply,D.time_apply hhead,D.time_apply hmid,D.time_apply htail,rawMinus]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Crossing
end
