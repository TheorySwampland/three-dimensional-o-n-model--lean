module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Flux.Contour
public import Mathlib.Analysis.Analytic.Uniqueness

/-! Continuation through a choice of two roundings. At each starting
point one of two limiting observations vanishes. Their product is
analytic even when the choice varies with the real parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn.Flux.Axis

open Filter QFTInfra.Foundation
open Wall.Separation.Patch.Analytic
open Stress.Fixed renaming Observable → Probe
open Stress.Fixed.Gap.Report renaming Test → TestBound
open scoped Topology

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {W X Y : ι → Probe}
    {T : Fin 3 → ι → Probe} {U : Ultrafilter ι} {C t e d : ℝ}

theorem propagate [l.NeBot] {K : Set ℝ} {x z : ℝ} {f g : ℝ → ι → ℝ}
    (hk : IsPreconnected K) (hx : K ∈ 𝓝 x) (hz : z ∈ K)
    (hf : ∀ u ∈ K, Around (Point 2) (Fin 3) l f u)
    (hg : ∀ u ∈ K, Around (Point 2) (Fin 3) l g u)
    (h : ∀ᶠ u in 𝓝 x, Tendsto (f u) l (𝓝 0) ∨ Tendsto (g u) l (𝓝 0)) :
    Tendsto (f z) l (𝓝 0) ∨ Tendsto (g z) l (𝓝 0) := by
  obtain ⟨a,ha,ha'⟩ := along hf
  obtain ⟨b,hb,hb'⟩ := along hg
  have hp : AnalyticOnNhd ℝ (fun u => a u * b u) K :=
    fun u hu => (ha u hu).mul (hb u hu)
  have he : (fun u => a u * b u) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hx,h] with u hu hh
    exact mul_eq_zero.mpr (hh.imp (tendsto_nhds_unique (ha' u hu))
      (tendsto_nhds_unique (hb' u hu)))
  have hzero : a z * b z = 0 := hp.eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const hk (mem_of_mem_nhds hx) he hz
  rcases mul_eq_zero.mp hzero with h₁ | h₂
  · exact Or.inl (h₁ ▸ ha' z hz)
  exact Or.inr (h₂ ▸ hb' z hz)

def channel (t : ℝ) := Set.Ioo (-(t/4)) t

theorem clear_swap {u v : ℝ} (h : Clear l N W u v) : Clear l N W v u := by
  obtain ⟨r,hr,hr',hd,hw⟩ := h
  refine ⟨r,hr,hr',by rw [dist_comm]; exact hd,?_⟩
  filter_upwards [hw] with i hi
  exact hi.mono fun _ hy => And.symm hy

structure Path (U : Ultrafilter ι) (N : ι → ℕ) (W X Y : ι → Probe) (t : ℝ) : Prop where
  grows : Tendsto N (U : Filter ι) atTop
  test : ∀ i, TestBound (W i) 1
  upper : Walk.Priced (U : Filter ι) N X
  lower : Walk.Priced (U : Filter ι) N Y
  clear : ∀ u > t, ∀ v ∈ channel t, Clear (U : Filter ι) N W u v

theorem Path.extend (h : Path U N W X Y t) (hc : Contour U N T C)
    (ht : 0 < t) (he : 0 < e) (he' : e ≤ t) (hd : t < d)
    {a : ℝ → ℝ → ι → ℤ} {b c : ℝ → ι → ℤ} {p : ι → ℤ}
    (ha : ∀ v u, Limit (U : Filter ι) N (a v u) u)
    (hb : ∀ v, Limit (U : Filter ι) N (b v) v)
    (hc' : ∀ v, Limit (U : Filter ι) N (c v) v)
    (hp : ∀ v, a v d = p) (hz : c 0 = b 0)
    (hstart : ∀ u ∈ Set.Ioo t (t+e), ∀ v ∈ Set.Ioo (t-e) t,
      Tendsto (pair W X Y (a v u) (b v)) (U : Filter ι) (𝓝 0) ∨
      Tendsto (pair W X Y (a v u) (c v)) (U : Filter ι) (𝓝 0)) :
    Tendsto (pair W X Y p (b 0)) (U : Filter ι) (𝓝 0) := by
  have hfirst (v : ℝ) (hv : v ∈ Set.Ioo (t-e) t) :
      Tendsto (pair W X Y p (b v)) (U : Filter ι) (𝓝 0) ∨
      Tendsto (pair W X Y p (c v)) (U : Filter ι) (𝓝 0) := by
    have hv' : v ∈ channel t := ⟨by linarith [hv.1],hv.2⟩
    rw [← hp v]
    refine propagate (f := fun u => pair W X Y (a v u) (b v))
      (g := fun u => pair W X Y (a v u) (c v)) isPreconnected_Ioi
      (Ioi_mem_nhds (show t < t+e/2 by linarith)) hd
      (fun u hu => hc.around h.grows h.test h.upper h.lower (ha v) (hb v) (h.clear u hu v hv'))
      (fun u hu => hc.around h.grows h.test h.upper h.lower (ha v) (hc' v) (h.clear u hu v hv')) ?_
    filter_upwards [Ioo_mem_nhds (show t < t+e/2 by linarith)
      (show t+e/2 < t+e by linarith)] with u hu
    exact hstart u hu v hv
  have hlim : Limit (U : Filter ι) N p d := hp 0 ▸ ha 0 d
  have hsecond := propagate (f := fun v => pair W Y X (b v) p) (g := fun v => pair W Y X (c v) p)
    (K := channel t) (l := (U : Filter ι)) isPreconnected_Ioo
    (Ioo_mem_nhds (show -(t/4) < t-e/2 by linarith) (show t-e/2 < t by linarith))
    (show (0:ℝ) ∈ channel t from ⟨by linarith,ht⟩)
    (fun v hv => hc.around h.grows h.test h.lower h.upper hb hlim (clear_swap (h.clear d hd v hv)))
    (fun v hv => hc.around h.grows h.test h.lower h.upper hc' hlim (clear_swap (h.clear d hd v hv)))
  have hh := hsecond (by
    filter_upwards [Ioo_mem_nhds (show t-e < t-e/2 by linarith)
      (show t-e/2 < t by linarith)] with v hv
    simpa only [pair_swap W Y X] using hfirst v hv)
  simpa only [hz,pair_swap W Y X,or_self] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn.Flux.Axis
end
