module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Rate.Response
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform comparison of the two spatial integrals
with the physical, gated mixed response. All source and chart
parameters are read on the same visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Motion Source.Lattice
open QFTInfra.Foundation (Point)
open Optics (Moderate)
open scoped Topology

namespace Rate

open Final.Boundary

variable {B J₀ K m n R h G C A ε L J κ M : ℝ}

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {r : Rates} {δ d δ₀ δ₁ γ C₀ T : ℝ}

def General (s : Scene hν hS hp) :=
  s.Uniform fun r γ => ∃ C ≥ (1:ℝ), s.Late (Response s r γ C)

set_option maxHeartbeats 1000000 in
theorem uniform (ha : Variation.Fixed s) (hb : Single.Target s) : General s := by
  obtain ⟨B,hB⟩ := Optics.constants hν
  have hpos := zero_lt_one.trans_le hB.price.1
  obtain ⟨δ,hδ,δ₀,hd,C₀,hc,h₀⟩ := ha (B^2) (by positivity)
  obtain ⟨δ₁,he,C₁,_,T,ht,h₁⟩ := hb
  obtain ⟨J₀,K,C,L,J,κ,p₀⟩ := parameters hB ht
  obtain ⟨d,hd',a⟩ := safety hd he L (T+1) J κ
  have hc' : 1 ≤ max C₀ C₁ := hc.trans (le_max_left ..)
  refine ⟨d,hd',max C₀ C₁,hc',fun r hr => ?_⟩
  obtain ⟨V,hv,hw⟩ := h₀ r (Scene.relax hr a.ward (le_max_left ..))
  have hw' : s.Late (WardAt s r B V δ) := hw
  obtain ⟨N,η,hη,hb,ho⟩ := h₁ r (Scene.relax hr a.single (le_max_right ..))
    _ (a.outer hr p₀.order he)
  have hg := a.gate hr hc'
  have hx := single_at hη hb ho
  have hM : ∀ᶠ M : ℝ in atTop, 0 ≤ M ∧ 2 ≤ r.b_x*M ∧ K ≤ exp (κ*r.b_x*M) ∧
      T*(s.R.K+2) ≤ exp (κ*r.b_x*M) := by
    have h := tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop
      (mul_pos (zero_lt_one.trans_le p₀.order) hr.annulus.1))
    exact (eventually_ge_atTop 0).and
      (((tendsto_id.const_mul_atTop hr.annulus.1).eventually_ge_atTop 2).and
        ((h.eventually_ge_atTop K).and (h.eventually_ge_atTop _)))
  have hc'' := zero_le_one.trans p₀.bound
  have hl : 0 ≤ Approx.loss C := by unfold Approx.loss; positivity
  have hγ : ∀ᶠ γ in 𝓝[>] (0:ℝ), γ < r.b_x :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr.annulus.1)
  filter_upwards [hγ] with γ hy
  refine ⟨V+1+2*Approx.loss C,by linarith only [hv,hl],?_⟩
  refine ((Scene.Late.depth s s.threshold).and
    (hw'.and (hx.and (hg.and (late s hM))))).mono ?_
  rintro z hz ⟨h₀,h₁,h₂,h₃,hm,hn,hk,he'⟩
  have hh := a.order hr hδ p₀.order p₀.base (by linarith only [ht]) p₀.geometric hy.le hm hn
  exact p₀.response hr hv hz h₀ h₁ h₂ h₃ rfl hh hk he'

end Rate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
