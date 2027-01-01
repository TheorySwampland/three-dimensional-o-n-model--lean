module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Sample.Fit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Reference.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Select the real estimates before the lattice index. Their common power controls every active direction, including a moving distant site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource CompactSource Edge cut cut_one cut_zero cut_mem)
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed (Observable)
open Expansion (Series Schedule Segment Line affine raw adjusted weighted response)
open scoped Topology
open Stress.Fixed
open Equator.Quiet.Profile.Insertion (cut_smooth cut_compact)
open Source.Lattice (ChartData chartDecay chartDecay_pos)
open Source.Insertion (driveTest)

open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

namespace Sampling

variable {g : Primitive.Control} {u : Ultrafilter ℕ} {F : ℕ → Frame} {w : ℕ → Lattice.Window}
    {m q a : ℕ → ℝ} {A c d B b ε J r U C D p t s l : ℝ} {n : ℕ}
    {S : Schedule ν B}


open Motion
open Source.Lattice (ChartReference PowerTail chart_data chart_mass direction_smooth)
open Diagonal (active_radius)

variable {τ σ : ℕ → ℝ} {N h : ℝ}

theorem power (T : Rate ν) (z : Trial u ν F w a q m g (Scale.order T) d)
    (Z : Mixed.Table u ν (Cloud.time F) (Reference.reading F a))
    (hε : ε ∈ Ioc (0:ℝ) (1/1000)) (hp : 1+30*ε ≤ p)
    (ho : Outer.Estimate ν p D J) (ht : Tendsto τ u (𝓝 t))
    (hs : Tendsto σ u (𝓝 s)) (hs' : 0 < s)
    (H : WindowBound N) (hh : 0 < h) (hh' : h ≤ H.δ/2)
    (hc : ChartReference u F w a τ σ N ε C) :
    PowerTail u F w a τ σ N h := by
  obtain ⟨K,hK,r,hr,hk⟩ := chart_data Z z.setup H hh hh' ht hs hs' z.cutoff z.top
    z.exponent z.outer
  obtain ⟨M,hM,hm⟩ := chart_mass Z z.setup z.cutoff (Scale.field_unit hK)
  obtain ⟨S,n,hC,hD,he⟩ := Scale.select z.setup.free T g.cost_pos.le hε hp ho hK hr hM C
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp (Scale.estimate he)
  obtain ⟨R₁,hR₁⟩ := eventually_atTop.mp ((tendsto_rpow_atTop hε.1).eventually_ge_atTop
    (g.cost*10^33))
  let R := max (10^8) (max R₀ R₁)
  have hR : 1 ≤ R := le_trans (by norm_num) (le_max_left ..)
  have hv := hε.1
  refine ⟨4*ε,by positivity,2*K^2,by positivity,R,hR,?_⟩
  filter_upwards [z.fit hC he.positive n J,z.watch hε.1,hc,hk,hm,z.cutoff.eventually_gt_atTop 0,
    hs.eventually_const_lt hs'] with i hi hw hl hy hu hf hσ v hv x hx j hj ha
  have ht₀ : 10^8 ≤ ‖(F i).position j‖ := (le_max_left ..).trans hj
  have ht₁ : R₀ ≤ ‖(F i).position j‖ :=
    (le_max_left ..).trans ((le_max_right ..).trans hj)
  have ht₂ : R₁ ≤ ‖(F i).position j‖ :=
    (le_max_right ..).trans ((le_max_right ..).trans hj)
  have hg := And.intro (hR.trans hj) ha
  obtain ⟨h₁,h₂⟩ := hw _ hg ht₀ (hR₁ _ ht₂)
  have hν := z.setup.free
  rw [← z.setup.state i] at hν
  have hδ := hh'.trans (half_le_self H.gap.le)
  exact hR₀ _ ht₁ hi hu ⟨hν,hy v hv x hx,hK,hf,(Source.Lattice.length_smooth _ hσ.le _ _).continuous,
    (direction_smooth _ _ _ _ hh (hδ.trans (active_radius H hx).1)).continuous⟩
    h₁ rfl h₂ (by rw [hD]; exact hl v hv x hx _ hg)


end Sampling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
