module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet.Window
import Mathlib.Tactic.Linarith

/-! The entire lower orbit uses real smooth tests supported strictly inside its diamond. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet

open Filter MeasureTheory Complex Set Spectral
open scoped ContDiff Topology

variable {g : ℝ → ℝ} {q : ℝ} {z : ℂ}

open Poisson (squeeze transform)
open Tip (shift bend logRate zoom)

variable {σ : Measure ℝ} {C : ℝ}

theorem initial (hq : 0 < q) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (h : σ ≤ ENNReal.ofReal C • weight q) :
    ⇑(transfer q h (trajectory q g 0 0 0)) =ᵐ[σ] transform g := by
  obtain ⟨δ,hδ,he⟩ := jet_apply hq hg hc
  rw [trajectory_zero]
  refine (transfer_apply _ _ _).trans ((Measure.absolutelyContinuous_of_le_smul h).ae_eq ?_)
  simpa only [mul_zero,zero_div,Real.exp_zero,one_smul,one_mul,Poisson.squeeze_zero] using
    he 0 (by simpa using hδ) 0

theorem inside (hq : 0 < q) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (h : σ ≤ ENNReal.ofReal C • weight q) :
    ∃ L > (0:ℝ), ∀ a b : ℝ, L < a → L < b → ∀ t : ℝ, ∃ f : ℝ → ℝ,
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ioo (-a) b ∧
      ⇑(transfer q h (trajectory q g (shift a b t) (bend a b t) (logRate a b t))) =ᵐ[σ]
        transform f := by
  obtain ⟨R,hR,hs⟩ := room hc
  obtain ⟨δ,hδ,he⟩ := jet_apply hq hg hc
  refine ⟨max (4*R) δ⁻¹,by positivity,fun a b ha hb t => ?_⟩
  obtain ⟨hA,hA'⟩ := max_lt_iff.mp ha
  obtain ⟨hB,hB'⟩ := max_lt_iff.mp hb
  have ha' : 0 < a := by linarith only [hR,hA]
  have hb' : 0 < b := by linarith only [hR,hB]
  have h₀ := Tip.bottom ha' hb' (Real.exp_pos t)
  have hi : |bend a b t| < δ :=
    h₀.trans_lt (max_lt ((inv_lt_comm₀ ha' hδ).mpr hA') ((inv_lt_comm₀ hb' hδ).mpr hB'))
  have hk : |bend a b t| ≤ (4*R)⁻¹ :=
    h₀.trans (max_le (inv_strictAnti₀ (by positivity) hA).le (inv_strictAnti₀ (by positivity) hB).le)
  let f := squeeze q (bend a b t) g
  have hf : ContDiff ℝ ∞ f := by
    refine contDiff_iff_contDiffAt.mpr fun y => ?_
    exact (Poisson.squeeze_smooth q hR hs hg hk y).comp y
      (f := fun x : ℝ => (bend a b t,x)) (by fun_prop)
  refine ⟨shifted q (shift a b t) (logRate a b t) f,shifted_smooth _ _ _ hf,
    shifted_compact _ _ _ (Poisson.squeeze_compact q hR hs hk),?_,?_⟩
  · intro y hy
    obtain ⟨w,hw,rfl⟩ := shifted_support _ _ _ _ hy
    obtain ⟨x,hx,rfl⟩ := Poisson.squeeze_image q hR hs hk hw
    have ht := Real.exp_pos t
    have hm := Tip.center_pos ha' hb' ht
    rw [logRate,zoom,abs_of_pos ht,Real.exp_log (by positivity)]
    exact Tip.position_inside ha' hb' (point hR hA hB hx) ht
  refine (transfer_apply _ _ _).trans ((Measure.absolutelyContinuous_of_le_smul h).ae_eq ?_)
  filter_upwards [phase_apply q (shift a b t)
    (profile q (Poisson.jet q g 0 0) (bend a b t) (logRate a b t)),
    he _ hi (logRate a b t)] with x hx hy
  rw [trajectory,hx,hy,shifted_transform]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet
