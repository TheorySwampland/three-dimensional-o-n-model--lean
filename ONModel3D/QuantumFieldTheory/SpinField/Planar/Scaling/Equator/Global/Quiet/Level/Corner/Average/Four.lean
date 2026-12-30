module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Average.Weight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integrate an approximate four-term inequality. Two of its entries
can be shifted by any additional small radius d. Their error vanishes
as d tends to zero. The common allowance is paid only over an interval
of length proportional to the thickness. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Average

open Filter MeasureTheory Set
open scoped Topology

variable {a b c d s t h B C K L ε α β : ℝ} {η F G U V P : ℝ → ℝ}

/-- An increasing scalar reading between zero and B. -/
structure Rising (F : ℝ → ℝ) (B : ℝ) : Prop where
  mono : Monotone F
  nonneg : ∀ r, 0 ≤ F r
  bound : ∀ r, F r ≤ B

theorem Window.sum (w : Window η a b K) (hf : Monotone F) (hg : Monotone G)
    (hu : Monotone U) (hv : Monotone V) (hp : Monotone P)
    (h : ∀ r ∈ Ioo a b, F r + G r ≤ U r + V r + c + (P (r+t) - P (r+s))) :
    avg η F + avg η G ≤ avg η U + avg η V + (∫ r, η r) * c +
      (avg η (fun r => P (r+t)) - avg η (fun r => P (r+s))) := by
  have h₁ := (w.integrable hf).add (w.integrable hg)
  have h₂ := ((w.integrable hu).add (w.integrable hv)).add
    ((w.continuous.integrable_of_hasCompactSupport w.compact).mul_const c)
  have h₃ := (w.integrable (mono_shift hp t)).sub (w.integrable (mono_shift hp s))
  have he := integral_mono h₁ (h₂.add h₃) (by
    intro r
    simp only [Pi.add_apply,Pi.sub_apply]
    by_cases hr : r ∈ tsupport η
    · simpa only [mul_add,mul_sub] using mul_le_mul_of_nonneg_left (h r (w.support hr)) (w.nonneg r)
    · simp [image_eq_zero_of_notMem_tsupport hr])
  rw [integral_add' (w.integrable hf) (w.integrable hg),integral_add' h₂ h₃,
    integral_add' ((w.integrable hu).add (w.integrable hv))
      ((w.continuous.integrable_of_hasCompactSupport w.compact).mul_const c),
    integral_add' (w.integrable hu) (w.integrable hv),integral_mul_const,
    integral_sub' (w.integrable (mono_shift hp t)) (w.integrable (mono_shift hp s))] at he
  exact he

theorem Window.four (w : Window η a b K) (hf : Monotone F) (hg : Monotone G)
    (hu : Rising U B) (hv : Rising V B) (hp : Rising P ε) (hL : 0 ≤ L) (hh : 0 < h)
    (hi : ∀ d ∈ Ioo 0 h, ∀ r ∈ Ioo a b,
      F r + G r ≤ U (r+d) + V (r+d) + ε*h + (P (r+L*h) - P (r-L*h))) :
    avg η F + avg η G ≤ avg η U + avg η V + ε*h*((∫ r, η r) + 2*K*L) := by
  let A := avg η U + avg η V + ε*h*((∫ r, η r) + 2*K*L)
  have ht : Tendsto (fun d => A + 2*K*(d*B)) (𝓝[>] (0:ℝ)) (𝓝 A) := by
    have hd : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul,mul_zero,add_zero] using ((hd.mul_const B).const_mul (2*K)).const_add A
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin, (show ∀ᶠ d in 𝓝[>] (0:ℝ), d < h from
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_lt_const hh)] with d hd hd'
  have hd₀ : 0 < d := hd
  have he := w.sum hf hg (mono_shift hu.mono d) (mono_shift hv.mono d)
    hp.mono (s := -(L*h)) (t := L*h) (c := ε*h) (fun r hr =>
      by simpa only [← sub_eq_add_neg] using hi d ⟨hd₀,hd'⟩ r hr)
  have hl := w.shift hu.mono hu.nonneg hu.bound hd₀.le
  have hr := w.shift hv.mono hv.nonneg hv.bound hd₀.le
  have hs := w.span hp.mono hp.nonneg hp.bound (neg_le_self (mul_nonneg hL hh.le))
  dsimp only [A]
  linarith only [he,hl,hr,hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Average
