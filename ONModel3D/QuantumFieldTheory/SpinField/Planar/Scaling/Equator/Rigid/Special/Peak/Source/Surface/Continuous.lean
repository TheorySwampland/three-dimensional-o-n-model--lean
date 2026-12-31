module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Surface.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tangent.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Compact
import Mathlib.Tactic.Positivity

/-! Uniformity is deduced from the lattice limit with moving
marks. This works right up to the empty source even when taking
derivatives at zero would be singular. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Surface

open Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame)
open Optics (window Whole)
open Critical
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {C : ℝ}
    {u : Ultrafilter ℕ} {F : ℕ → Frame}
    {a r x l : ℕ → ℝ} {φ : ℝ → ℝ}

variable (h : Cloud.Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (Cloud.time F) (Reference.reading F a))
    (hρ : ∀ i, (F i).ρ = l i^2)

include h hρ

theorem continuous_chart {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}
    {p L : X → Point 2 → ℝ} {y : X → Point 2}
    (hp : ContDiff ℝ 1 (Function.uncurry p)) (hL : Continuous (Function.uncurry L))
    (hy : ContinuousOn y K) (hn : ∀ t ∈ K, y t ≠ 0)
    (hb : ∀ t ∈ K, ∃ B > (0:ℝ), ∀ᶠ s in 𝓝[K] t, ∀ q, p s q ∈ Icc 0 (B * Decay.density q)) :
    ContinuousOn (fun t => Cloud.compactPair A φ (p t) (L t) 0 (y t)) K := by
  let z i t := Lattice.siteAt (F i) (y t)
  let f i t := (F i).pair (l i) (l i) (z i t) (window (p t) i) (L t)/a i^2
  refine Lattice.Varying.continuous (u := u) (f := f) ?_ h.setup.large
  intro t ht s hs
  have hs' := hs.mono_right nhdsWithin_le_nhds
  have hz := Lattice.position_limit (F := F) h.setup.top ((hy t ht).tendsto.comp hs)
  have hf : Tendsto (fun i => L (s i) 0) u (𝓝 (L t 0)) :=
    (hL.tendsto (t,0)).comp (hs'.prodMk_nhds tendsto_const_nhds)
  have hsit : Expansion.Sites u F l l l (fun i => z i (s i)) (fun i => L (s i)) (y t) (L t) :=
    ⟨Eventually.of_forall hρ,Eventually.of_forall fun _ => le_rfl,
      Eventually.of_forall fun _ => le_rfl,h.hole,h.hole,hz,hn t ht,hf,
      (hL.tendsto (t,y t)).comp (hs'.prodMk_nhds hz)⟩
  obtain ⟨B,hB,hb'⟩ := hb t ht
  have ho : Tendsto (0 : ℕ → Point 2) u (𝓝 0) := tendsto_const_nhds
  refine Tangent.convergence h A hsit (B := B) (f := follow p s)
    ⟨?_,tracks h.setup.large hp.continuous hs',varies h.setup.large hp hs' ho,
      varies h.setup.large hp hs' hz⟩
  filter_upwards [hs.eventually hb'] with i hi
  have hc : Continuous (p (s i)) := hp.continuous.comp (continuous_const.prodMk continuous_id)
  exact applied hB hc.measurable hi i

theorem continuous_mul {p : Point 2 → ℝ} (hp : Whole p) (h₀ : 0 ≤ p)
    (h₁ : ContDiff ℝ 1 p) (L : Point 2 → ℝ) (hL : Continuous L) {y : Point 2} (hy : y ≠ 0) :
    ContinuousOn (fun T : ℝ => Cloud.compactPair A φ (T • p) L 0 y) (Icc 0 1) := by
  obtain ⟨M,hM,hm⟩ := hp
  refine continuous_chart h A hρ (p := fun T : ℝ => T • p) (L := fun _ => L)
    (y := fun _ => y) (contDiff_fst.mul (h₁.comp contDiff_snd))
    (hL.comp continuous_snd) continuousOn_const (fun _ _ => hy) ?_
  intro t _
  refine ⟨M,hM,?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs q
  exact ⟨mul_nonneg hs.1 (h₀ q), (mul_le_of_le_one_left (h₀ q) hs.2).trans
    ((le_abs_self _).trans (hm.bound _))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Surface
end
