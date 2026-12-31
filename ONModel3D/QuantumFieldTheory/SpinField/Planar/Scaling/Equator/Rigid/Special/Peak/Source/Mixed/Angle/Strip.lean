module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angle.Germ
public import Mathlib.Analysis.Convex.Topology

/-! Evenness and the reflection identity hold on the full strip.
On the imaginary diameter the two identities give real values. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angle

open Complex Filter Set
open scoped Classical Topology
open scoped ComplexConjugate

variable {f : ℂ → ℂ} {z : ℂ}

theorem strip_real (x : ℝ) : (x:ℂ) ∈ strip := by simp [strip]

theorem strip_neg (hz : z ∈ strip) : -z ∈ strip := by simpa [strip] using hz

theorem strip_connected : IsPreconnected strip := by
  have he : strip = (Complex.imCLM.toLinearMap ⁻¹' Set.Ioo (-1:ℝ) 1) :=
    Set.ext fun z => show |z.im| < 1 ↔ -1 < z.im ∧ z.im < 1 from abs_lt
  rw [he]
  exact ((convex_Ioo (-1:ℝ) 1).linear_preimage _).isPreconnected

theorem from_real {g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f strip)
    (hg : AnalyticOnNhd ℂ g strip) (he : ∀ x : ℝ, f x = g x) :
    Set.EqOn f g strip :=
  hf.eqOn_of_preconnected_of_eventuallyEq hg strip_connected (strip_real 0)
    (real_germ (hf _ (strip_real 0)) (hg _ (strip_real 0)) (.of_forall he))

theorem Slice.reflect (h : Slice f) (hz : z ∈ strip) : f (-z) = f z :=
  from_real (f := fun w => f (-w))
    (fun _ hw => (h.analytic _ (strip_neg hw)).comp analyticAt_id.neg)
    h.analytic h.even hz

theorem Slice.conjugate (h : Slice f) (hz : z ∈ strip) : conj (f (conj z)) = f z := by
  have ho : IsOpen strip := isOpen_lt Complex.continuous_im.abs continuous_const
  have hd : DifferentiableOn ℂ (conj ∘ f ∘ conj) strip := by
    intro w hw
    have hv : conj w ∈ strip := by simpa [strip] using hw
    apply DifferentiableAt.differentiableWithinAt
    simpa only [conj_conj] using (h.analytic _ hv).differentiableAt.conj_conj
  refine from_real (hd.analyticOnNhd ho) h.analytic (fun x => ?_) hz
  simp only [Function.comp_apply,conj_ofReal]
  exact Complex.conj_eq_iff_im.mpr (h.real x)

theorem Slice.imaginary (h : Slice f) {y : ℝ} (hy : |y| < 1) :
    (f (I*y)).im = 0 := by
  have hz : I*(y:ℂ) ∈ strip := by simpa [strip] using hy
  have ht := h.conjugate hz
  rw [map_mul,conj_I,conj_ofReal,neg_mul,h.reflect hz] at ht
  exact Complex.conj_eq_iff_im.mp ht

theorem disk_strip : Metric.ball (0:ℂ) 1 ⊆ strip := by
  intro w hw
  exact lt_of_le_of_lt (Complex.abs_im_le_norm w) (by simpa [Metric.mem_ball] using hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angle
end
