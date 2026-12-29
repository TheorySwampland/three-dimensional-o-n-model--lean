module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet.Pull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet.Boundary

/-! Transfer the packet through the tip map by a single bounded operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet

open Filter MeasureTheory Complex Set Spectral
open scoped ContDiff Topology

variable {g : ℝ → ℝ} {q : ℝ} {z : ℂ}

open Plane (H wave factor turn)
open UniqueCFT.Modular.Borchers

variable {a b u : ℝ}

def curve (q a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (T : H q →L[ℂ] H q) (g : ℝ → ℝ) (z : ℂ) :=
  T (dilation q (Tip.unit a b) (Tip.unit_pos ha hb) (trial q g z))

theorem curve_le (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (hp : tsupport g ⊆ Ioi 0)
    {T : H q →L[ℂ] H q} (ht : ‖T‖ ≤ 1) (hz : z ∈ strip) :
    ‖curve q a b ha hb T g z‖ ≤ ‖vector q g 1‖ := by
  unfold curve
  refine (T.le_of_opNorm_le ht _).trans ?_
  rw [one_mul,LinearIsometry.norm_map]
  exact trial_maximum hq hg hc hp hz

theorem map_bounded {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (A : E →L[ℂ] F) {X : ℂ → E}
    (h : Half.Bounded X) : Half.Bounded (fun z => A (X z)) := by
  obtain ⟨B,_,hb⟩ := h.bound
  exact Half.Bounded.of_bound (A.differentiable.comp_differentiableOn h.diff)
    (A.continuous.comp_continuousOn h.continuous)
    (fun z hz => (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb z hz) (norm_nonneg _)))

theorem curve_bounded (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (hp : tsupport g ⊆ Ioi 0)
    (T : H q →L[ℂ] H q) : Half.Bounded (curve q a b ha hb T g) :=
  map_bounded T (map_bounded (dilation q (Tip.unit a b) (Tip.unit_pos ha hb)).toContinuousLinearMap
    (trial_bounded hq hg hc hp))

theorem curve_real (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (hp : tsupport g ⊆ Ioi 0)
    {T : H q →L[ℂ] H q} (hT : ∀ w : ℂ, 0 < w.im →
      T (wave q (-I*w)) = factor q w • (↑((a+b)^(q/2)) : ℂ) • wave q (-I*turn a b w))
    (hz : Complex.exp z = u) (hu : u ≠ 0) (hr : ∀ y ∈ tsupport g, 1+Tip.unit a b*u*y ≠ 0) :
    ⇑(curve q a b ha hb T g z) =ᵐ[weight q] fun x : ℝ =>
      Complex.exp (z * (q/2 : ℝ)) * ↑((Tip.unit a b)^(q/2)) *
        ∫ y : ℝ, (g y : ℂ) * kernel a b q ((↑(Tip.unit a b*u) : ℂ)*y) x := by
  have hd := Tip.unit_pos ha hb
  have he := kernel_real hq (add_pos ha hb) hg hc hp hT (mul_ne_zero hd.ne' hu) hr
  rw [curve,trial,map_smul,hz,dilate hq hg hc hp (by simp) (ofReal_ne_zero.mpr hu) hd,
    ← IsScalarTower.algebraMap_smul ℂ ((Tip.unit a b)^(q/2)),
    show algebraMap ℝ ℂ ((Tip.unit a b)^(q/2)) = (↑((Tip.unit a b)^(q/2)):ℂ) from rfl,
    ← ofReal_mul,smul_smul,map_smul]
  filter_upwards [he,Lp.coeFn_smul (Complex.exp (z * (q/2:ℝ)) * ↑((Tip.unit a b)^(q/2)))
    (T (vector q g (↑(Tip.unit a b*u))))] with x hx hy
  rw [hy,Pi.smul_apply,smul_eq_mul,hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet
end
