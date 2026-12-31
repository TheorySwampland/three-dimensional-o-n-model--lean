module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Route
import Mathlib.Tactic.Linarith

/-! Local Hölder control and the common calibration suffice at
each endpoint. The outer radius can be arbitrarily small, hence
chosen in common for the two endpoints and the separating wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion
open Critical Stress.Fixed
open scoped Topology

def Varies (u : Ultrafilter ℕ) (g : ℕ → Point 2 → ℝ) (p : ℕ → Point 2) : Prop :=
  ∃ α > (0:ℝ), ∃ H ≥ (0:ℝ), ∃ R > (0:ℝ), ∀ᶠ i in u, Regular (g i) (p i) α H R

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ} {F : ℕ → Frame}
    {C B D t s : ℝ} {a r x l v : ℕ → ℝ} {φ : ℝ → ℝ}
    {p : ℕ → Site} {g w : ℕ → Point 2 → ℝ}

theorem Varies.exponent (h : Varies u g (fun i => (F i).position (p i))) (T : Rate ν) :
    ∃ σ ∈ Ioc (0:ℝ) T.E.α, ∃ H ≥ (0:ℝ), ∀ᶠ j in atTop, ∀ᶠ i in u,
      Regular (g i) ((F i).position (p i)) σ H (exp (-j)) := by
  obtain ⟨α,hα,H,hH,R,hR,hr⟩ := h
  refine ⟨min α T.E.α,⟨lt_min hα T.E.test.gain,min_le_right ..⟩,H,hH,?_⟩
  filter_upwards [tendsto_exp_neg_atTop_nhds_zero.eventually_le_const hR,
    tendsto_exp_neg_atTop_nhds_zero.eventually_le_const (by norm_num : (0:ℝ) < 1/34)]
    with j hj hj'
  filter_upwards [hr] with i hi y hy
  refine (hi y (by linarith only [hy,hj])).trans (mul_le_mul_of_nonneg_left ?_ hH)
  rcases dist_nonneg (x := y) (y := (F i).position (p i)) |>.eq_or_lt with he | he
  · rw [← he,zero_rpow hα.ne',zero_rpow (lt_min hα T.E.test.gain).ne']
  exact Real.rpow_le_rpow_of_exponent_ge he (by linarith only [hy,hj']) (min_le_left ..)

theorem Endpoint.mono (h : Endpoint u F a v p g w φ s t D B) {B' : ℝ} (hb : B ≤ B') :
    Endpoint u F a v p g w φ s t D B' :=
  ⟨h.bound.mono fun _ hi => hi.mono hb,h.approx⟩

theorem Route.endpoint (h : Route u F ν a r x l C φ) (P : Pricing ν B) (T : Rate ν)
    (hf : ∀ᶠ i in u, PositiveSource (g i) B)
    (hg : Tendsto (fun i => g i ((F i).position (p i))) u (𝓝 s))
    (hw : Tendsto (fun i => w i ((F i).position (p i))) u (𝓝 t))
    (hh : Varies u g (fun i => (F i).position (p i)))
    (hv : ∀ᶠ i in u, l i ≤ v i) (hv' : Tendsto v u (𝓝 0)) :
    ∀ᶠ j in atTop, ∃ A : ℝ, Endpoint u F a v p g w φ s t (T.margin*exp (-j)) A := by
  obtain ⟨σ,hσ,H,hH,he⟩ := hh.exponent T
  obtain ⟨K,hK,hk⟩ := edge
  have ht := (tendsto_exp_neg_atTop_nhds_zero.const_mul T.margin).const_mul 8
  rw [mul_zero,mul_zero] at ht
  filter_upwards [h.calibration.coefficient _ _ hw _ one_pos,he,
    tendsto_exp_neg_atTop_nhds_zero.eventually_le_const one_pos,
    ht.eventually_le_const one_pos] with j hj hj' hb hd
  have hp := exp_pos (-j)
  have hd' := mul_pos (by linarith only [T.margin_ge] : 0 < T.margin) hp
  refine ⟨_, Cloud.endpoint h.calibration hg hw (h.setup.sensor h.fine P hf hd' hd p)
    (h.shortens P T hb rfl hd' hd hσ hk hK hf hH hj'
      (m := 1 + |φ j + t * Reference.shiftValue φ 1|) ?_ (hv.and (hv'.eventually_le_const hp)) hv')⟩
  filter_upwards [hj] with i hi
  rw [Frame.correction_eq]
  have he := dist_triangle ((F i).coefficient (exp (-j)) (w i ((F i).position (p i))) / a i)
    (φ j + t * Reference.shiftValue φ 1) 0
  rw [Real.dist_0_eq_abs,Real.dist_0_eq_abs] at he
  exact he.trans (add_le_add hi.le le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
