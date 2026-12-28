module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Deficit.Magnetization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Graph
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Triangle
import ONModel3D.StatisticalMechanics.FixedCenter.Four.Column.Definition

/-! A transverse pair of subprofiles can lose no more than the
whole transverse second moment. Ward identifies the latter at full
field with the longitudinal magnetization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Deficit

open StatisticalMechanics LeeYang Stiffness.Slab
open LayerBridge.Capacity (exchange)

variable {I E : Type} [Fintype I] [Fintype E] (u v : E → I) {J : E → ℝ}

def pair (J : E → ℝ) (d f g : I → ℝ) : ℝ :=
  ∑ x, ∑ y, f x * g y * kernel (N := 2) 0 1 u v J d x y

theorem pair_mean (J : E → ℝ) (f g : I → ℝ) :
    pair u v J 0 f g = mean (exchange (N := 2) u v J)
      (fun σ => projection f 1 σ * projection g 1 σ) := by
  have hm := mean_double (continuous_act (N := 2) 0 u v J 0)
    (F := fun x y σ => (σ x).val 1 * (σ y).val 1)
    (fun x y => (ExternalField.Decay.continuous_coord x 1).mul
      (ExternalField.Decay.continuous_coord y 1)) (fun x y => f x * g y)
  have h0 : act (N := 2) 0 u v J 0 = exchange u v J := by
    funext σ
    simp [act,projection]
  rw [← h0]
  refine hm.symm.trans (congrArg _ (funext fun σ => ?_))
  rw [projection,projection,Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem pair_ward (J : E → ℝ) (h : I → ℝ) :
    pair u v J h h h = mean (act (N := 2) 0 u v J h) (projection h 0) := by
  rw [FixedCenter.Four.Column.mean_projection (continuous_act _ _ _ _ _)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [FixedCenter.Four.Column.mag, kernel_ward (j := 1) (by decide), Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [mul_assoc]

variable {f g h : I → ℝ}

theorem pair_loss (hJ : ∀ e, 0 ≤ J e) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hs : ∀ x, f x + g x ≤ h x) :
    pair u v J 0 f g - Planar.Current.Twist.Graph.cross u v J f g ≤
      pair u v J 0 h h - pair u v J h h h := by
  change pair u v J 0 f g - pair u v J (f + g) f g ≤ _
  simp only [pair, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  have hp (z) : 0 ≤ (f + g) z := add_nonneg (hf z) (hg z)
  have hu : kernel (N := 2) 0 1 u v J (f+g) x y ≤ kernel 0 1 u v J 0 x y :=
    kernel_anti (by decide) (by decide) (by decide) hJ (fun _ => le_rfl) hp x y
  have hv : kernel (N := 2) 0 1 u v J h x y ≤ kernel 0 1 u v J (f+g) x y :=
    kernel_anti (by decide) (by decide) (by decide) hJ hp hs x y
  rw [← mul_sub,← mul_sub]
  exact mul_le_mul (mul_le_mul ((le_add_of_nonneg_right (hg x)).trans (hs x))
      ((le_add_of_nonneg_left (hf y)).trans (hs y)) (hg y) ((hp x).trans (hs x)))
    (sub_le_sub_left hv _) (sub_nonneg.mpr hu)
    (mul_nonneg ((hp x).trans (hs x)) ((hp y).trans (hs y)))

theorem cross_bound [Nonempty I] (hJ : ∀ e, 0 ≤ J e) (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ x, 0 ≤ g x) (hs : ∀ x, f x + g x ≤ h x) :
    let L := mean (N := 2) (exchange u v J)
    L (fun σ => projection f 1 σ * projection g 1 σ) ≤
      Planar.Current.Twist.Graph.cross u v J f g +
        (L (fun σ => projection h 1 σ ^ 2) - L (fun σ => projection h 0 σ ^ 2)) +
        (3 * L (fun σ => projection h 0 σ ^ 2) ^ 2 - L (fun σ => projection h 0 σ ^ 4)) / 6 := by
  dsimp only
  have ha := pair_loss u v hJ hf hg hs
  rw [pair_mean,pair_mean, pair_ward] at ha
  simp_rw [← sq] at ha
  have hb := projection_bound (PhaseDiagram.Decay.Product.admits_exchange (N := 2) 0 u v hJ)
    (h := h) (fun x => (add_nonneg (hf x) (hg x)).trans (hs x))
  unfold act at ha
  linarith only [ha,hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Deficit
end
