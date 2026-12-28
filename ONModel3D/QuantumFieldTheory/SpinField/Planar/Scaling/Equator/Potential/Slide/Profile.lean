module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Aperture
import Mathlib.Tactic.Linarith

/-! Use monotonicity only in the aperture, without changing the
order of the aperture and mesh limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Slide

/-- All fixed relative multiples of all sufficiently small apertures
have the same local L¹ radial limit on this realization. -/
structure Profile (g : ℝ → ℝ → ℝ) (t : ℕ → ℝ) (f : ℝ → ℝ) (B : ℝ) : Prop where
  positive : 0 < B
  integrable : ∀ u ∈ Ioc 0 B, ∀ t a, IntegrableOn (fun s => g u (t + s)) (band a)
  limit_integrable : ∀ a, IntegrableOn f (band a)
  limit : ∀ d : ℕ → ℝ, Tendsto d atTop (𝓝[>] 0) → Radial (g ∘ d) t f

variable {g : ℝ → ℝ → ℝ} {t b d : ℕ → ℝ} {f : ℝ → ℝ} {B : ℝ}

private theorem between {a : ℕ} {l u v : ℝ → ℝ} (hf : IntegrableOn f (band a))
    (hl : IntegrableOn l (band a)) (hu : IntegrableOn u (band a))
    (hv : IntegrableOn v (band a)) (h₁ : ∀ s, l s ≤ v s) (h₂ : ∀ s, v s ≤ u s) :
    mass a (fun s => v s - f s) ≤
      mass a (fun s => l s - f s) + mass a (fun s => u s - f s) := by
  have h0 : IntegrableOn (fun s => |v s - f s|) (band a) := (hv.sub hf).abs
  have hlow : IntegrableOn (fun s => |l s - f s|) (band a) := (hl.sub hf).abs
  have hhigh : IntegrableOn (fun s => |u s - f s|) (band a) := (hu.sub hf).abs
  unfold mass
  rw [← integral_add hlow hhigh]
  apply setIntegral_mono_on h0 (hlow.add hhigh) measurableSet_Icc
  intro s _
  simp only [Pi.add_apply]
  exact abs_le.mpr
    ⟨by linarith only [h₁ s, neg_abs_le (l s - f s), abs_nonneg (u s - f s)],
     by linarith only [h₂ s, le_abs_self (u s - f s), abs_nonneg (l s - f s)]⟩

theorem Profile.of_aperture (hb : Aperture b B)
    (ho : ∀ s, AntitoneOn (fun u => g u s) (Ioc 0 B))
    (hi : ∀ u ∈ Ioc 0 B, ∀ t a, IntegrableOn (fun s => g u (t + s)) (band a))
    (hf : ∀ a, IntegrableOn f (band a)) (hr : Radial (g ∘ b) t f) : Profile g t f B := by
  refine ⟨(hb.valid 0).1.trans_le (hb.valid 0).2, hi, hf, ?_⟩
  intro d hd a
  refine Metric.tendsto_nhds.mpr fun ε he => eventually_curry_iff.mpr ?_
  have hgood := eventually_curry_iff.mp ((hr a).eventually_lt_const (half_pos he))
  obtain ⟨j, hj⟩ := hgood.exists
  filter_upwards [hd.eventually self_mem_nhdsWithin,
    (hd.mono_right nhdsWithin_le_nhds).eventually_le_const (hb.valid j).1] with k hk hk'
  have hkB : d k ∈ Ioc 0 B := ⟨hk, hk'.trans (hb.valid j).2⟩
  obtain ⟨l, hl, hl'⟩ := (hgood.and
    ((hb.small.mono_right nhdsWithin_le_nhds).eventually_le_const hkB.1)).exists
  filter_upwards [hj, hl] with i hi₁ hi₂
  have hle := between (hf a) (hi _ (hb.valid j) (t i) _) (hi _ (hb.valid l) (t i) _)
    (hi _ hkB (t i) _) (fun s => ho _ hkB (hb.valid j) hk')
    (fun s => ho _ (hb.valid l) hkB hl')
  have hm (q : ℝ → ℝ) : 0 ≤ mass a q := integral_nonneg fun _ => abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hm _)]
  exact hle.trans_lt ((add_lt_add hi₁ hi₂).trans_eq (add_halves _))

end Slide

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
