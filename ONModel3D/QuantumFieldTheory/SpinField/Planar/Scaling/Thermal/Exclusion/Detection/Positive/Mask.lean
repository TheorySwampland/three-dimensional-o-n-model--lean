module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Operator
public import ONModel3D.StatisticalMechanics.BondTransform

/-! Continuous nonnegative averaging kernels of finite rank on every
finite spin square. The averaging radius is arbitrary and independent
of the number of coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical

open Metric
variable {I : Type} [Fintype I]

def FiniteRank (K : Kernel I) : Prop :=
  ∃ (s : Finset (Config I)) (f g : ↥s → Test I),
    ∀ x y, K.value (x,y) = ∑ i, f i x * g i y

theorem FiniteRank.sandwich {S : Smoother I} (h : FiniteRank S.toKernel) (B : Form I) :
    FiniteRank (B.sandwich S) := by
  obtain ⟨s, f, g, h⟩ := h
  have he (x : Config I) : S.row x = ∑ i, f i x • g i := by
    ext y
    rw [Smoother.row_eq,h]
    simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
  refine ⟨s,f,fun i => ⟨fun y => B.pairing (g i) (S.row y),
    (B.pairing (g i)).continuous.comp S.row.continuous⟩,?_⟩
  intro x y
  change B.pairing (S.row x) (S.row y) = _
  rw [he x,map_sum,sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl

def Narrow (S : Smoother I) (ε : ℝ) : Prop :=
  ∀ x y, ε ≤ dist x y → S.value (x,y) = 0

namespace Smoother

variable {ε : ℝ}

theorem exists_patch (I : Type) [Fintype I] (he : 0 < ε) :
    ∃ s : Finset (Config I), ∃ w : ↥s → Test I,
      (∀ i x, 0 ≤ w i x) ∧ (∀ x, ∑ i, w i x = 1) ∧
      (∀ i, 0 < ∫ x, w i x ∂prior I) ∧
      ∀ x y, ε ≤ dist x y → ∀ i, w i x * w i y = 0 := by
  have hε := half_pos he
  have hc : (Set.univ : Set (Config I)) ⊆ ⋃ x, ball x (ε/2) :=
    fun x _ => Set.mem_iUnion.mpr ⟨x,mem_ball_self hε⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover _ (fun _ => isOpen_ball) hc
  let f (i : ↥s) (x : Config I) := max 0 (ε/2 - dist x i.val)
  let g (x : Config I) := ∑ i, f i x
  have hf (i) : Continuous (f i) := by unfold f; fun_prop
  have hg : Continuous g := continuous_finsetSum _ fun i _ => hf i
  have hp (x) : 0 < g x := by
    obtain ⟨y,hy,hh⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    refine Finset.sum_pos' (fun i _ => le_max_left ..) ⟨⟨y,hy⟩,Finset.mem_univ _,?_⟩
    exact lt_max_of_lt_right (sub_pos.mpr (mem_ball.mp hh))
  let w (i : ↥s) : Test I :=
    ⟨fun x => f i x / g x, (hf i).div hg (fun x => (hp x).ne')⟩
  have hw (i x) : 0 ≤ w i x := div_nonneg (le_max_left ..) (hp x).le
  refine ⟨s,w,hw,?_,?_,?_⟩
  · intro x
    change (∑ i, f i x / g x) = 1
    rw [← Finset.sum_div]
    exact div_self (hp x).ne'
  · intro i
    have : (prior I).IsOpenPosMeasure :=
      Measure.pi.isOpenPosMeasure (fun _ : I => sphereLaw 2)
    refine (w i).continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (.of_compactSpace _) (hw i) (x := i.val) ?_
    exact (div_pos (lt_max_of_lt_right (by simpa using hε :
      (0:ℝ) < ε/2 - dist i.val i.val)) (hp _)).ne'
  · intro x y hxy i
    have hu : ε/2 ≤ dist x i.val ∨ ε/2 ≤ dist y i.val := by
      by_contra! h
      linarith only [h.1,h.2,hxy,dist_triangle x i.val y, dist_comm i.val y]
    change f i x / g x * (f i y / g y) = 0
    rcases hu with h | h
    · simp [f,max_eq_left (sub_nonpos.mpr h)]
    · simp [f,max_eq_left (sub_nonpos.mpr h)]

theorem exists_narrow (I : Type) [Fintype I] (he : 0 < ε) :
    ∃ S : Smoother I, FiniteRank S.toKernel ∧ Narrow S ε := by
  obtain ⟨s,w,hw,ho,hm,hd⟩ := exists_patch I he
  let m (i : ↥s) := ∫ y, w i y ∂prior I
  let f (i : ↥s) : Test I := ⟨fun x => w i x / m i, (w i).continuous.div_const _⟩
  let K : Kernel I :=
    ⟨fun z => ∑ i, f i z.1 * w i z.2,
      continuous_finsetSum _ fun i _ =>
        ((f i).continuous.comp continuous_fst).mul ((w i).continuous.comp continuous_snd),
      fun z => Finset.sum_nonneg fun i _ =>
        mul_nonneg (div_nonneg (hw ..) (hm i).le) (hw ..)⟩
  have hs (x y) : K.value (x,y) = K.value (y,x) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    change w i x / m i * w i y = w i y / m i * w i x
    ring
  have ht (x) : (∫ y, K.value (x,y) ∂prior I) = 1 := by
    change (∫ y, ∑ i, f i x * w i y ∂prior I) = 1
    rw [integral_finsetSum _ (fun i _ =>
      ((w i).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _)]
    refine Eq.trans ?_ (ho x)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]
    exact div_mul_cancel₀ _ (hm i).ne'
  refine ⟨⟨K,hs,ht⟩,⟨s,f,w,fun _ _ => rfl⟩,?_⟩
  intro x y h
  refine Finset.sum_eq_zero fun i _ => ?_
  change w i x / m i * w i y = 0
  rw [div_mul_eq_mul_div,hd x y h i,zero_div]

end Smoother

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive
end
