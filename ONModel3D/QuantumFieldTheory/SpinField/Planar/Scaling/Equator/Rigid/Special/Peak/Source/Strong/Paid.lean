module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Increment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Test
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The same endpoint bounds hold at every tested centre. Choose the wall before either the source or the limiting position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource Edge)
open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.Foundation (Point)
open Stress.Fixed (Observable)
open Cloud (Route time leg)
open scoped Topology
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {F : ℕ → Frame} {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {H C : ℝ}

open Equator.Quiet.Profile.Primitive (Control)

structure Invoice (G : Frame) (a l : ℝ) (z : Site) (f ω : Point 2 → ℝ)
    (M σ d b : ℝ) : Prop where
  full : Paid (G.region z d) (G.site f) (leg G a l z f ω) (M/d^4)
  change : ∀ v ∈ Icc l b, Paid (G.region z d) (G.site f)
    (leg G a l z f ω - leg G a v z f ω) (M/d^4 * (v/d)^(σ/2))

def Bills (u : Ultrafilter ℕ) (F : ℕ → Frame) (a l : ℕ → ℝ) (H M σ : ℝ) : Prop :=
  ∀ s ∈ Ioc (0:ℝ) 1, ∃ d > (0:ℝ), 10^8*d ≤ s ∧ s ≤ M*d ∧
    ∃ b > (0:ℝ), d ≤ M*b ∧ ∀ {f ω : Point 2 → ℝ} {p : Point 2},
    Test f ω H p → ∀ {z : ℕ → Site}, Tendsto (fun i => (F i).position (z i)) u (𝓝 p) →
    ∀ᶠ i in u, Invoice (F i) (a i) (l i) (z i) (Optics.window f i) ω M σ d b

theorem bills (h : Route u F ν a r x l C φ) (hd : Deformation.Drift φ)
    {g : Control} (S : Frame.Shell ν ceiling g) (hH : 0 ≤ H) :
    ∃ M ≥ (1:ℝ), Bills u F a l H M S.σ := by
  obtain ⟨J,D,hD,hj⟩ := corrections h.calibration hd hH
  let M := max (reach S.T J) (toll S.P S.T C S.K H S.σ D)
  have hm : S.T.margin ≤ reach S.T J := le_add_of_nonneg_left (by positivity)
  have hh := hm.trans (le_max_left (reach S.T J) (toll S.P S.T C S.K H S.σ D))
  refine ⟨M,le_trans (by norm_num : (1:ℝ) ≤ 2) (S.T.margin_ge.trans hh),?_⟩
  intro s hs
  obtain ⟨j,hJ,d,hp,he,hu,hv⟩ := select_radius S.T J hs
  have hb := exp_pos (-(j:ℝ))
  have hw := S.T.margin_mul hb.le
  rw [he] at hw
  have hu' := hu.trans hs.2
  obtain ⟨_,ht,ht'⟩ := toll_bound S.P S.T C S.K H S.σ (zero_le_one.trans hD)
    ⟨hp,by linarith only [hu']⟩ he
  have hk := div_le_div_of_nonneg_right
    (show toll S.P S.T C S.K H S.σ D ≤ M from le_max_right ..) (pow_nonneg hp.le 4)
  refine ⟨d,hp,hu,hv.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hp.le),_,
    hb,he.symm.le.trans (mul_le_mul_of_nonneg_right hh hb.le),?_⟩
  intro f ω p t z hz
  have hω := (t.continuous.tendsto p).comp hz
  have hσ := S.holder
  filter_upwards [h.slice,h.prepared S.P,h.hole.eventually_le_const hb,
    h.power.eventually_le_const (half_pos hσ.1),hj j hJ hω t.length,
    (tendsto_natCast_atTop_atTop.mono_left h.setup.large).eventually_ge_atTop (‖p‖+2),
    (Metric.tendsto_nhds.mp hz 1 one_pos)] with i hi hi' hl hr hc hn hz'
  have hf := t.regular (by linarith only [S.reserve,S.small.2])
    (by linarith only [hw,hu'] : 34*exp (-(j:ℝ)) ≤ 1) hn hz'.le
  obtain ⟨h₁,h₂⟩ := hi.leg hi' (by linarith only [hw,hu']) he
    (by linarith only [hu']) hσ hr S.edge S.edge_pos (t.positive i) hH hf hc
    (show l i ∈ Icc (l i) (exp (-j)) from ⟨le_rfl,hl⟩)
  refine ⟨h₁.mono (ht.trans hk),fun v hv => (h₂ v hv).mono ?_⟩
  exact mul_le_mul_of_nonneg_right (ht'.trans hk)
    (rpow_nonneg (div_nonneg (((exp_pos _).le.trans hi.scale).trans hv.1) hp.le) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
