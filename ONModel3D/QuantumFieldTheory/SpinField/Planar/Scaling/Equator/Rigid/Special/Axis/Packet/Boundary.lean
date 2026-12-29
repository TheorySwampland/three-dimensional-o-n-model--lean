module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet.Kernel
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Boundary evaluation by a vertical approach. The support condition
is only needed for the formula, since the trial already extends strongly. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet

open Filter MeasureTheory Complex Set Spectral
open scoped ContDiff Topology

variable {g : ℝ → ℝ} {q : ℝ} {z : ℂ}

open Plane (H wave factor turn)

variable {a b u : ℝ}

private theorem kernel_continuous (a b q x : ℝ) (hz : (1+z).re ≠ 0) :
    ContinuousAt (fun w => kernel a b q w x) z := by
  have h : 1+z ≠ 0 := fun e => hz (by rw [e,zero_re])
  have hs : -I*(1+z) ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    right
    rw [neg_mul,neg_im,mul_im,I_re,I_im,zero_mul,one_mul,zero_add,neg_ne_zero]
    exact hz
  have hf : ContinuousAt (factor q) z :=
    continuousAt_const.mul ((continuousAt_const.mul
      (continuousAt_const.add continuousAt_id)).cpow continuousAt_const hs)
  have ht : ContinuousAt (turn a b) z :=
    ((continuousAt_const.mul continuousAt_id).sub continuousAt_const).div
      (continuousAt_const.add continuousAt_id) h
  exact (hf.mul continuousAt_const).mul
    (((continuousAt_const.mul ht).mul continuousAt_const).cexp)

private theorem vertical (a b q x : ℝ) (hg : Continuous g)
    (hr : ∀ y ∈ tsupport g, 1+u*y ≠ 0) :
    Continuous (fun p : ℝ × ℝ =>
      (g p.2:ℂ) * kernel a b q ((u+I*p.1)*p.2) x) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hy : p.2 ∈ tsupport g
  · have he : (1+((u:ℂ)+I*p.1)*p.2).re ≠ 0 := by simpa using hr _ hy
    have h : Continuous (fun p : ℝ × ℝ => ((u:ℂ)+I*p.1)*p.2) := by fun_prop
    exact (continuous_ofReal.comp (hg.comp continuous_snd)).continuousAt.mul
      ((kernel_continuous a b q x he).comp (f := fun p : ℝ × ℝ => ((u:ℂ)+I*p.1)*p.2)
        h.continuousAt)
  have he : ∀ᶠ w : ℝ × ℝ in 𝓝 p, w.2 ∉ tsupport g :=
    continuous_snd.continuousAt.eventually ((isClosed_tsupport g).isOpen_compl.mem_nhds hy)
  exact (continuousAt_const (y := (0:ℂ))).congr (he.mono fun w hw => by
    simp [image_eq_zero_of_notMem_tsupport hw])

theorem kernel_limit (a b q x : ℝ) (hg : Continuous g) (hc : HasCompactSupport g)
    (hr : ∀ y ∈ tsupport g, 1+u*y ≠ 0) :
    Tendsto (fun t : ℝ => ∫ y : ℝ, (g y:ℂ) * kernel a b q ((u+I*t)*y) x)
      (𝓝[>] 0) (𝓝 (∫ y : ℝ, (g y:ℂ) * kernel a b q ((u:ℂ)*y) x)) := by
  have ht := continuousOn_integral_of_compact_support (μ := volume)
    (s := (univ : Set ℝ))
    (f := fun (t y : ℝ) => (g y:ℂ) * kernel a b q ((u+I*t)*y) x) hc.isCompact
    (vertical a b q x hg hr).continuousOn
    (fun _ _ _ hy => by simp [image_eq_zero_of_notMem_tsupport hy])
  simpa only [ofReal_zero,mul_zero,add_zero] using
    (continuousOn_univ.mp ht).continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto

theorem kernel_real (hq : 0 < q) (ha : 0 < a+b) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (hp : tsupport g ⊆ Ioi 0)
    {T : H q →L[ℂ] H q} (hT : ∀ w : ℂ, 0 < w.im →
      T (wave q (-I*w)) = factor q w • (↑((a+b)^(q/2)) : ℂ) • wave q (-I*turn a b w))
    (hu : u ≠ 0) (hr : ∀ y ∈ tsupport g, 1+u*y ≠ 0) :
    ⇑(T (vector q g u)) =ᵐ[weight q] fun x : ℝ =>
      ∫ y : ℝ, (g y : ℂ) * kernel a b q ((u:ℂ)*y) x := by
  let v (t : ℝ) : ℂ := u + I * t
  have hv : Tendsto v (𝓝[>] 0) (𝓝 ↑u) := by
    simpa [v] using (show Continuous v by unfold v; fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  have hu' (t : ℝ) (ht : 0 < t) : 0 < (v t).im := by simpa [v]
  have hi : ∀ᶠ t in 𝓝[>] 0, 0 ≤ (v t).im :=
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).mono
      fun _ ht => (hu' _ ht).le
  have hl := T.continuous.continuousAt.tendsto.comp
    (vector_limit hq hg hc hp (by simp) (ofReal_ne_zero.mpr hu) hi hv)
  obtain ⟨t,ht,ht'⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae'
  have he (i : ℕ) : ∀ᵐ x ∂weight q, 0 < t i →
      T (vector q g (v (t i))) x =
        ∫ y : ℝ, (g y:ℂ) * kernel a b q (v (t i)*y) x := by
    by_cases h : 0 < t i
    · exact (kernel_open hq ha hg hc hp hT (hu' _ h)).mono fun _ e _ => e
    exact .of_forall fun _ hh => (h hh).elim
  filter_upwards [ht',ae_all_iff.mpr he] with x hx hy
  refine tendsto_nhds_unique hx ((kernel_limit a b q x hg.continuous hc hr).comp ht |>.congr' ?_)
  filter_upwards [ht.eventually self_mem_nhdsWithin] with i hi
  exact (hy i hi).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet
