module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Unit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Realize the approximation at every fixed parameter of the affine segment. No uniform convergence of the underlying physical pairs in that parameter is needed. -/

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
open Cloud (compactPair)
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (cut_zero cut_one cut_mem)
open Equator.Quiet.Profile.Primitive (Control)
open Expansion (Schedule Series Line adjusted weighted response affine)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {F : ℕ → Frame} {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {H C : ℝ}

    {f g ω : Point 2 → ℝ} {y : Point 2} {M s d b σ R K J : ℝ}
    {N m : ℕ} {z : ℕ → Site}
variable {D V U v t B L ε : ℝ} {j : Site} {n : ℕ} {c : Control} {S : Frame.Shell ν ceiling c}

theorem window_eq (h : HasCompactSupport f) :
    ∀ᶠ i : ℕ in atTop, Optics.window f i = f := by
  obtain ⟨R,hR⟩ := h.isBounded.exists_norm_le
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop R] with i hi
  funext p
  by_cases hp : f p = 0
  · rw [Optics.window,hp,zero_mul]
  exact in_window ((hR p (subset_tsupport f hp)).trans hi)

theorem Path.limit (h : Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (time F) (Reference.reading F a))
    (path : Path f g H D n y) (hy : y ≠ 0)
    (hz : Tendsto (fun i => (F i).position (z i)) u (𝓝 y)) (ht : |t| ≤ 1/2) :
    Tendsto (fun i => response (F i) (a i) (l i) (l i) (z i) f g 0 t)
      u (𝓝 (compactPair A φ (affine f g (t/2)) 0 0 y)) := by
  have hh := Expansion.half_mem ht
  have hf := (path.test _ hh).left
  refine (Near.pair_limit h A hf.whole (fun p => (hf.bounded p).1)
    hf.smooth continuous_zero hz hy).congr' ?_
  filter_upwards [(window_eq (path.positive _ hh).compact).filter_mono h.setup.large] with i hi
  rw [hi]
  rfl

def Uniform (u : Ultrafilter ℕ) (F : ℕ → Frame) (a : ℕ → ℝ) (U : ℝ) :=
  ∀ᶠ i in u, |(F i).coefficient 1 0 / a i| ≤ U

theorem uniform (h : Route u F ν a r x l C φ) : ∃ U > (0:ℝ), Uniform u F a U :=
  Expansion.unit_charge (p := 0) (w := 0) (s := 0) h tendsto_const_nhds


theorem model (h : Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (time F) (Reference.reading F a))
    (hρ : ∀ i, (F i).ρ = l i ^ 2) (hu : Uniform u F a U)
    (hD : 1 ≤ D) (hm : Modest S.P D n) (hH : 0 ≤ H)
    (path : Path f g H D n y) (hv : v ∈ Ioc (0:ℝ) b)
    (hb : 10^8*(S.T.margin*b) ≤ 1) (hy : 10^8*(S.T.margin*b) ≤ ‖y‖) :
    let Q := charges S C U D hH
    let Y := fun t => compactPair A φ (affine f g (t/2)) 0 0 y
    Model u Y (Q.ceiling |Y 0| * v^(-(14:ℝ))) (D^2)
      ((D^2+1)*((Q.error+1)*b^(-(10:ℝ))*v^(S.σ/2))) := by
  intro Q Y
  have hp := hv.1
  have hp' := hp.trans_le hv.2
  have hd : 0 < S.T.margin*b := lt_of_lt_of_le (by positivity) (S.T.margin_mul hp'.le)
  have hy' : y ≠ 0 := norm_pos_iff.mp (by linarith only [hy,hd])
  let z i := Lattice.siteAt (F i) y
  have hz : Tendsto (fun i => (F i).position (z i)) u (𝓝 y) :=
    Lattice.position_limit (F := F) h.setup.top tendsto_const_nhds
  have hr : ∀ᶠ i in u, Release (F i) (a i) (l i) (z i) f g v (Y 0) D
      (Q.ceiling |Y 0| * v^(-(14:ℝ))) ((Q.error+1)*b^(-(10:ℝ))*v^(S.σ/2)) := by
    filter_upwards [h.slice,h.prepared S.P,h.power.eventually_le_const (half_pos S.holder.1),
      hu,h.hole.eventually_le_const hp,pairings h S.separate hd,
      hz.norm.eventually_const_le (show 10^7*(S.T.margin*b) < ‖y‖ by linarith only [hd,hy]),
      Metric.tendsto_nhds.mp hz 1 one_pos] with i hi hi' hq hc hl hw hj hj'
    exact release (h.setup.state i) hD hm path hH hi hi' (hρ i) hq hc hb hj hj'.le
      ⟨hl,hv.2⟩ hw
  refine ⟨⟨fun i => scaledSeries (F i) (a i) (l i) (z i) f g (Y 0) v,
    hr.mono (fun _ hi => hi.series),?_⟩⟩
  intro t ht
  have he : 0 ≤ Q.error := by
    have h₁ := Q.fee_nonneg
    have h₂ := Q.full_nonneg
    have h₃ := Q.separate
    unfold Schedule.error
    positivity
  have ht' := path.limit h A hy' hz ht
  have hε : 0 < (Q.error+1)*b^(-(10:ℝ))*v^(S.σ/2) := by positivity
  filter_upwards [hr,Metric.tendsto_nhds.mp ht' _ hε] with i hi hi'
  rw [Real.dist_eq] at hi'
  exact hi.bound t ht (Y t) hi'.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
