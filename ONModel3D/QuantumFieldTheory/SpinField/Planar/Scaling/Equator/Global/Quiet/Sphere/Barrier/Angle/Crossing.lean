module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Angle.Exterior
import Mathlib.Tactic.Ring

/-! A pair of aligned annuli transports a reading to the next inner
window, while the terminal test remains unchanged in the exterior.
The second moment is always taken on the side before the next cut. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Angle

open MeasureTheory StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open Stress.Fixed.Gap.Pressure
open StatisticalMechanics.LayerBridge.Twist (pinned fixAngles given marginal)

variable {V : Type} [Fintype V] [DecidableEq V] {W A B D : Reading V}
    {S T U O P : Finset V} {k l : ℝ}

variable {F G C E Z : Reading V} {I J : Finset V}

private theorem localized (hZ : Ferro Z) (hb : B = C*Z)
    (ha : Supported O A) (hc : Supported U C) (hz : Supported T Z)
    (hd : Supported (I ∪ J) D) (ho : O ⊆ U) (hi : I ⊆ O) (hj : J ⊆ U)
    (hs : S ⊆ O) (hf : Supported S F) :
    Supported U (transfer T (A*B*D) A B F) := by
  have hw : A*B*D = A*C*D*Z := by rw [hb,← mul_assoc,mul_right_comm _ Z D]
  have hu := product (product (ha.mono ho) hc) (hd.mono (Finset.union_subset (hi.trans ho) hj))
  exact (boundary hZ hz hw hb (hf.mono (hs.trans ho)) hu hc
    (show T ∩ U ⊆ T from Finset.inter_subset_left)
    (fun _ ht hu => Finset.mem_inter.mpr ⟨ht,hu⟩)).mono Finset.inter_subset_right

private theorem balance_le (hd : Disjoint O P) (hA : Ferro A) (hB : Ferro B)
    (hD : Ferro D) (hE : Ferro E) (ha : Supported O A) (hb : Supported P B)
    (hd' : Supported (I ∪ J) D) (he : Supported T E)
    (hT : T ⊆ P) (hI : I ⊆ O) (hi : Disjoint T J) (hk : 1 < k)
    (hq : Aligned B T J k) : factor (A*B*D) B E ≤ k := by
  have hl : Disjoint T (O ∪ J) :=
    Finset.disjoint_union_right.mpr ⟨Disjoint.mono_left hT hd.symm,hi⟩
  have ho : Supported (O ∪ J) (A*D) := product (ha.mono Finset.subset_union_left)
    (hd'.mono (Finset.union_subset_union hI (Finset.Subset.refl _)))
  refine factor_le hB (hA.mul hD) hE (by rw [mul_comm A, mul_assoc]) ho he hl
    (zero_le_one.trans hk.le) (aligned_comm ?_)
  exact aligned_extend hb Finset.subset_union_right
    (fun _ hx hy => (Finset.mem_union.mp hx).resolve_left
      (Finset.disjoint_left.mp hd.symm hy)) (aligned_comm hq)

theorem crossing (hd : Disjoint O P) (hA : Ferro A) (hB : Ferro B)
    (hD : Ferro D) (hE : Ferro E) (hZ : Ferro Z)
    (ha : Supported O A) (hb : Supported P B) (hd' : Supported (I ∪ J) D)
    (he : Supported T E) (hz : Supported T Z) (hc : Supported U C)
    (hS : S ⊆ O) (hT : T ⊆ P) (hI : I ⊆ O) (hJ : J ⊆ P)
    (ho : O ⊆ U) (hj : J ⊆ U) (hi : Disjoint (S ∪ T) (I ∪ J)) (hk : 1 < k)
    (hp : Aligned A S I k) (hq : Aligned B T J k)
    (hw : W = A*B*D*E) (hb' : B = C*Z)
    (hF : Continuous F) (hf : Supported S F)
    (hG : Continuous G) (hg : Supported T G) (h₀ : Twist.average (B*E) G = 0) :
    ∃ L : Reading V, Continuous L ∧ Supported U L ∧
      Twist.average B (L*L) ≤ (k*k-1) * Twist.average A (F*F) ∧
      Twist.average W (F*G)^2 ≤ k^2 * Twist.average (B*E) (L*G)^2 := by
  have hW := (hA.mul hB).mul hD
  refine ⟨transfer T (A*B*D) A B F,continuous_transfer T A hW hB hF,
    localized hZ hb' ha hc hz hd' ho hI hj hS hf,
    bridge hd hA hB hD ha hb hd' hS hT hI hJ hi hk hp hq hF hf,?_⟩
  rw [hw,join A hW hB hE he hF hG hg h₀,mul_pow]
  have hh := balance_le hd hA hB hD hE ha hb hd' he hT hI
    (Disjoint.mono Finset.subset_union_right Finset.subset_union_right hi) hk hq
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (factor_pos hW hB hE).le hh _) (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Angle
