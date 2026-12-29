module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Contraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A vector of lowest radial energy keeps its direction when it is read on
a tangent plane. Conjugation by a small radius turns the change of surface
into a radial contraction, and no lower energy can amplify the error. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Filter Set
open Real (exp log)
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {J : Conjugation E}
    {l : Flow (Motion E)} {p : ℝ → E →L[ℂ] E}

namespace Heats

variable (h : Heats J l p)
include h

/-- Heat depends continuously on its time and on the vector. -/
theorem heat_tendsto {ι : Type*} {w : Filter ι} {f : ι → ℝ} {g : ι → E} {a : ℝ} {x : E}
    (hf : ∀ᶠ i in w, 0 ≤ f i) (ha : 0 ≤ a) (hfa : Tendsto f w (𝓝 a)) (hg : Tendsto g w (𝓝 x)) :
    Tendsto (fun i => p (f i) (g i)) w (𝓝 (p a x)) := by
  have hz : Tendsto (fun b => p b x) (𝓝[≥] 0) (𝓝 x) := by
    rw [← insert_Ioi, nhdsWithin_insert, tendsto_sup]
    refine ⟨tendsto_pure_left.mpr fun U hU => ?_, h.strong x⟩
    rw [h.zero]
    exact mem_of_mem_nhds hU
  have hd : Tendsto (fun i => |f i - a|) w (𝓝[≥] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun _ => abs_nonneg _⟩
    simpa only [sub_self, abs_zero] using (hfa.sub_const a).abs
  have h₁ := tendsto_iff_norm_sub_tendsto_zero.mp (hz.comp hd)
  have h₂ := tendsto_iff_norm_sub_tendsto_zero.mp hg
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
    (by simpa only [add_zero] using h₂.add h₁))
  filter_upwards [hf] with i hi
  have ht : ‖p (f i) x - p a x‖ ≤ ‖p |f i - a| x - x‖ := by
    rcases le_total a (f i) with hq | hq
    · have he := h.add a (f i - a) ha (sub_nonneg.mpr hq) x
      rw [add_sub_cancel] at he
      rw [he, abs_of_nonneg (sub_nonneg.mpr hq), ← map_sub]
      exact h.contract a ha _
    · have he := h.add (f i) (a - f i) hi (sub_nonneg.mpr hq) x
      rw [add_sub_cancel] at he
      rw [he, abs_of_nonpos (sub_nonpos.mpr hq), neg_sub, norm_sub_rev, ← map_sub]
      exact h.contract _ hi _
  calc
    _ = ‖p (f i) (g i - x) + (p (f i) x - p a x)‖ := by rw [map_sub, sub_add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (h.contract _ hi _) ht)

/-- The tangent change of surface is conjugate to a triangular product. -/
theorem tangent_radial {b s : ℝ} (hb : 0 ≤ b) (hs : s ∈ Ioc (0:ℝ) 1) (x : E) :
    l (log (1 + b)) (J.push (p b) (radial J l p s x)) =
      radial J l p s (J.push (p (b * (1 + s) / (2 + b * (1 + s))))
        (l (log ((2 + b * (1 + s)) ^ 2 / (4 * (1 + b))))
          (p (b * (1 - s) / (2 + b * (1 + s))) x))) := by
  have hs₀ := hs.1
  have hn : 0 ≤ 1 - s := by linarith [hs.2]
  have hN : 0 < 2 + b * (1 + s) := by positivity
  have h₁ : 0 ≤ (1 - s) / (1 + s) := div_nonneg hn (by linarith)
  have h₂ : 0 ≤ b * (1 + s) / (2 + b * (1 + s)) := by positivity
  have h₃ : 0 ≤ b * (1 - s) / (2 + b * (1 + s)) := div_nonneg (mul_nonneg hb hn) hN.le
  have hz : 1 + (1 - s) / (1 + s) * (b * (1 + s) / (2 + b * (1 + s))) =
      2 * (1 + b) / (2 + b * (1 + s)) := by
    field_simp
    ring
  have hp : 0 < 2 * (1 + b) / (2 + b * (1 + s)) := by positivity
  have hD : 0 < (1 + s) ^ 2 / (4 * s) := by positivity
  have hT : 0 < (2 + b * (1 + s)) ^ 2 / (4 * (1 + b)) := by positivity
  have hB : 0 < 1 + b := by positivity
  rw [radial_apply, radial_apply, h.mul_cell h₁ h₁ h₃ h₂, hz, h.push_add hb h₁,
    h.down _ (add_nonneg hb h₁), dilate_add]
  have e₁ : exp (-log (1 + b)) * (b + (1 - s) / (1 + s)) = (1 - s) / (1 + s) +
      exp (-(log ((1 + s) ^ 2 / (4 * s)) + log (2 * (1 + b) / (2 + b * (1 + s))))) *
        (b * (1 + s) / (2 + b * (1 + s))) := by
    rw [Real.exp_neg, Real.exp_neg, Real.exp_add, Real.exp_log hB, Real.exp_log hD, Real.exp_log hp]
    field_simp
    ring
  have e₂ : log (1 + b) + log ((1 + s) ^ 2 / (4 * s)) = log ((1 + s) ^ 2 / (4 * s)) +
      log ((2 + b * (1 + s)) ^ 2 / (4 * (1 + b))) +
        2 * log (2 * (1 + b) / (2 + b * (1 + s))) := by
    rw [two_mul, ← Real.log_mul hB.ne' hD.ne', ← Real.log_mul hp.ne' hp.ne',
      ← Real.log_mul hD.ne' hT.ne', ← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
    norm_num
  have e₃ : (1 - s) / (1 + s) = exp (-(log (2 * (1 + b) / (2 + b * (1 + s))) +
      log ((2 + b * (1 + s)) ^ 2 / (4 * (1 + b))))) * ((1 - s) / (1 + s)) +
        b * (1 - s) / (2 + b * (1 + s)) := by
    rw [Real.exp_neg, Real.exp_add, Real.exp_log hp, Real.exp_log hT]
    field_simp
    ring
  rw [← e₁, ← e₂, ← e₃]

/-- A lowest vector of an invariant subspace is unchanged by the tangent
change of surface, up to the power of its energy. -/
theorem lowest {W : Submodule ℂ E} {d : ℝ} (hW : ∀ s ∈ Ioc (0:ℝ) 1, ∀ x ∈ W,
      ‖radial J l p s x‖ ≤ s ^ d * ‖x‖)
    (hp : ∀ a, 0 ≤ a → ∀ x ∈ W, p a x ∈ W) (hc : ∀ a, 0 ≤ a → ∀ x ∈ W, J.push (p a) x ∈ W)
    (hl : ∀ t, ∀ x ∈ W, l t x ∈ W) {v : E} (hv : v ∈ W)
    (he : ∀ s ∈ Ioc (0:ℝ) 1, radial J l p s v = (s ^ d : ℝ) • v) {b : ℝ} (hb : 0 ≤ b) :
    l (log (1 + b)) (J.push (p b) v) = ((1 + b) ^ (-d) : ℝ) • v := by
  let B (s : ℝ) := b * (1 + s) / (2 + b * (1 + s))
  let A (s : ℝ) := b * (1 - s) / (2 + b * (1 + s))
  let T (s : ℝ) := log ((2 + b * (1 + s)) ^ 2 / (4 * (1 + b)))
  let Z (s : ℝ) := J.push (p (B s)) (l (T s) (p (A s) v))
  have hN (s : ℝ) (hs : 0 ≤ s) : 0 < 2 + b * (1 + s) := by positivity
  have hm : (1 + b)⁻¹ ∈ Ioc (0:ℝ) 1 := ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
  have hlim (f : ℝ → ℝ) (hf : ContinuousAt f 0) : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    hf.tendsto.mono_left nhdsWithin_le_nhds
  have hs01 : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioc (0:ℝ) 1 := Ioc_mem_nhdsGT one_pos
  have hAn : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 ≤ A s := by
    filter_upwards [hs01] with s hs
    exact div_nonneg (mul_nonneg hb (by linarith [hs.2])) (hN s hs.1.le).le
  have hBn : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 ≤ B s := by
    filter_upwards [hs01] with s hs
    have := hs.1
    change 0 ≤ b * (1 + s) / (2 + b * (1 + s))
    positivity
  have hZ : Tendsto Z (𝓝[>] 0) (𝓝 (((1 + b)⁻¹ ^ d : ℝ) • v)) := by
    have hd : (2 + b * (1 + (0:ℝ))) ≠ 0 := (hN 0 le_rfl).ne'
    have h₁ := h.heat_tendsto hAn (by change 0 ≤ b * (1 - 0) / (2 + b * (1 + 0)); positivity)
      (hlim A (ContinuousAt.div (by fun_prop) (by fun_prop) hd)) (tendsto_const_nhds (x := v))
    have h₂ : Tendsto (fun s => l (T s) (p (A s) v)) (𝓝[>] 0) (𝓝 (l (T 0) (p (A 0) v))) := by
      have hT := hlim T (ContinuousAt.log (ContinuousAt.div (by fun_prop) (by fun_prop)
        (by positivity)) (by positivity))
      have hu := ((h.dilation (p (A 0) v)).tendsto (T 0)).comp hT
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
        (fun s => ?_) (by simpa only [add_zero] using
          (tendsto_iff_norm_sub_tendsto_zero.mp h₁).add (tendsto_iff_norm_sub_tendsto_zero.mp hu)))
      calc
        _ = ‖l (T s) (p (A s) v - p (A 0) v) + (l (T s) (p (A 0) v) - l (T 0) (p (A 0) v))‖ := by
          rw [map_sub, sub_add_sub_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add ((l _).norm_map _).le le_rfl)
    have h₃ := (J.act.continuous.tendsto _).comp (h.heat_tendsto hBn
      (by change 0 ≤ b * (1 + 0) / (2 + b * (1 + 0)); positivity)
      (hlim B (ContinuousAt.div (by fun_prop) (by fun_prop) hd))
      ((J.act.continuous.tendsto _).comp h₂))
    have hr := he _ hm
    rw [radial_apply] at hr
    have e₁ : (1 - (1 + b)⁻¹) / (1 + (1 + b)⁻¹) = A 0 := by
      change _ = b * (1 - 0) / (2 + b * (1 + 0))
      field_simp
      ring
    have e₂ : B 0 = A 0 := by
      change b * (1 + 0) / _ = b * (1 - 0) / _
      ring
    have e₃ : log ((1 + (1 + b)⁻¹) ^ 2 / (4 * (1 + b)⁻¹)) = T 0 := by
      change _ = log ((2 + b * (1 + 0)) ^ 2 / (4 * (1 + b)))
      congr 1
      field_simp
      ring
    rw [e₁, e₃, J.push_apply] at hr
    have hq : J.act (p (B 0) (J.act (l (T 0) (p (A 0) v)))) = ((1 + b)⁻¹ ^ d : ℝ) • v := by
      rw [e₂]
      exact hr
    rw [← hq]
    exact h₃
  have hin (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) : Z s ∈ W := by
    have hA : 0 ≤ A s := div_nonneg (mul_nonneg hb (by linarith [hs.2])) (hN s hs.1.le).le
    have hB : 0 ≤ B s := by
      have := hs.1
      change 0 ≤ b * (1 + s) / (2 + b * (1 + s))
      positivity
    exact hc _ hB _ (hl _ _ (hp _ hA _ hv))
  have hz : Tendsto (fun s => ‖Z s - ((1 + b)⁻¹ ^ d : ℝ) • v‖) (𝓝[>] 0) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hZ
  have hbound : ∀ᶠ s in 𝓝[>] (0:ℝ),
      ‖l (log (1 + b)) (J.push (p b) v) - ((1 + b)⁻¹ ^ d : ℝ) • v‖ ≤
        ‖Z s - ((1 + b)⁻¹ ^ d : ℝ) • v‖ := by
    filter_upwards [hs01] with s hs
    have hsd : 0 < s ^ d := Real.rpow_pos_of_pos hs.1 d
    have h₁ := h.tangent_radial hb hs v
    rw [he s hs, ContinuousLinearMap.map_smul_of_tower, ← Complex.coe_smul (s ^ d), map_smul] at h₁
    have h₂ : radial J l p s (Z s - ((1 + b)⁻¹ ^ d : ℝ) • v) = ((s ^ d : ℝ) : ℂ) •
        (l (log (1 + b)) (J.push (p b) v) - ((1 + b)⁻¹ ^ d : ℝ) • v) := by
      rw [map_sub, smul_sub, h₁, ContinuousLinearMap.map_smul_of_tower, he s hs, Complex.coe_smul,
        smul_comm]
    have h₃ := hW s hs _ (W.sub_mem (hin s hs) (W.smul_of_tower_mem ((1 + b)⁻¹ ^ d : ℝ) hv))
    rw [h₂, norm_smul, Complex.norm_real, Real.norm_of_nonneg hsd.le] at h₃
    exact le_of_mul_le_mul_left h₃ hsd
  have hfin := ge_of_tendsto hz hbound
  rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hfin)

end Heats

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
