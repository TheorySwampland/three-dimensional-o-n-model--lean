module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Calibrated
import Mathlib.Tactic.Linarith

/-! A cap for the normalization parameter is imposed only after
the channel is fixed. Reducing the parameter reduces the energy
tolerance with the same power law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Precision

open MeasureTheory StatisticalMechanics Critical Filter
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale
open Layer.Match Layer.Match.Normalize
open Draw (Stable)
open UniqueCFT.Report (Law)
local notation "Ω" => SpinConfiguration 2

variable {ν : State} {ψ : RealTest} {e freq δ lo hi s₀ s₁ η K T M : ℝ}
    {I A : Type} [Fintype I] [Fintype A] {R : (I → ℝ) → Law A}

theorem choose (h : Stable R K) (hm : 0 ≤ M) (hl : 0 < lo) (hh : lo ≤ hi)
    (hs₀ : 0 < s₀) (hs₁ : s₀ ≤ s₁) (he : 0 < η) (hT : 0 < T) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t ≤ T ∧ Choice R lo hi s₀ s₁ M η t := by
  have h₂ := mul_pos hl hs₀
  have h₃ := mul_le_mul hh hs₁ hs₀.le (hl.le.trans hh)
  obtain ⟨B,u,hB,hu,hu',hb⟩ := parameters h.nonneg hm h₂ h₃ (half_pos he)
  let t := min u T
  have ht := lt_min hu hT
  have ht' := (min_le_left u T).trans hu'
  have hc : cost t (lo*s₀) (hi*s₁) M (t^2) ≤ cost u (lo*s₀) (hi*s₁) M (u^2) := by
    have htu : t ≤ u := min_le_left ..
    have hs := h₂.le.trans h₃
    rw [cost,cost,sq,sq,mul_div_cancel_right₀ _ ht.ne',mul_div_cancel_right₀ _ hu.ne']
    exact add_le_add (div_le_div_of_nonneg_right htu h₂.le)
      (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right htu hm) htu) hs)
  have ha := (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc
    (mul_nonneg h.nonneg hB.le))).trans hb
  refine ⟨t,ht,ht',min_le_right ..,?_⟩
  intro J _
  have hG := stable J h ht ht'
  obtain ⟨ξ,hξ,hq⟩ := Draw.precision (Slot I J) (mul_nonneg hG.nonneg (hl.le.trans hh)) he
  refine ⟨ξ,hξ,?_⟩
  intro π c s X Y h₁ h₄ hx hy hp hE hd
  have ha' : c*s ∈ Set.Icc (lo*s₀) (hi*s₁) :=
    ⟨mul_le_mul h₁.1 h₄.1 hs₀.le (hl.le.trans h₁.1),
      mul_le_mul h₁.2 h₄.2 (hs₀.le.trans h₄.1) (hl.le.trans hh)⟩
  have hv := (mean h ht ht' h₂ ha' hB hx hp hE).trans ha
  exact (transfer h hG (hl.le.trans h₁.1) h₁.2 hx hy hv hd).trans (by linarith only [hq])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Precision

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Stair

open MeasureTheory StatisticalMechanics Critical Filter
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale
open UniqueCFT.Report (Law)
open Band.Tree (combine)
open Letter (Sensor)
open Normalize (Slot)
open Draw (Stable)

variable {I E : Type} [Fintype I] [Fintype E] {T : (I → ℝ) → Law E}
    {ν : State} {ψ : RealTest} {e freq δ lo hi s₀ s₁ η K T₀ : ℝ}

theorem Uniform.capped (h : Uniform ν ψ e freq δ lo hi)
    (hν : IsFreeBoundaryState NonGaussian.betaChi ν) (hl : 0 < lo) (hh : lo ≤ hi)
    (hs₀ : 0 < s₀) (hs₁ : s₀ ≤ s₁) (he : 0 < η) (h₀ : 0 < T₀)
    (f : I → RealTest) (j : I → Fin 2) (hT : Stable T K) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t ≤ T₀ ∧ Calibrated ν ψ e freq δ s₀ s₁ η f j T t := by
  obtain ⟨M,hm,hM⟩ := main_bound hν f
  obtain ⟨t,ht,hb,ht₀,hc⟩ := Letter.Restart.Precision.choose hT hm hl hh hs₀ hs₁ (half_pos he) h₀
  refine ⟨t,ht,hb,ht₀,?_⟩
  intro J _ g
  obtain ⟨ξ,hξ,hq⟩ := hc J
  obtain ⟨W,hw⟩ := weights f g
  have hs := hs₀.trans_le hs₁
  have hr := Normalize.stable J hT ht hb
  have hu := Filter.eventually_all.mpr
    (fun d : Slot I J => error hν (bundle f g d) hs hξ)
  filter_upwards [h hr W s₁ η he,hu] with m hm' hu'
  intro l o D _ P H F z π i hL hP hz hπ ha hT'
  have hs' := (abs_of_pos (hs₀.trans_le hz.1)).trans_le hz.2
  obtain ⟨c,hc',hm''⟩ := hm' hL hP
  refine hm'' (z := z) (w := coefficient m f g) (j := color J j)
    (Q := sensor ν o (combine m l) f j T hT') (π := π) (i := i)
    hs' (hw m) hπ ?_
  refine hq (X := total ν o (combine m l) f g j i)
    (Y := coarse ν o l m z f g j i) hc' hz
    (continuous_readings ..) (continuous_coarse ..) (hM hπ.inside g j) ha ?_
  exact fun d => hu' d hπ.inside hs' (color J j d)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Stair
end
