module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Identity
import Mathlib.Tactic.Linarith

/-! The full exponential weighting is read on the same grid as
the moving scalar and magnetic points. The field can change with
the grid and the mollifier has no prescribed speed of decay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point Config)
open scoped Topology ENNReal

open Peak.Wall (terminal tendsto_terminal)
open Mixed (Symbol slot Table)
open Source.Lattice (siteAt)
open Stress.Fixed (Observable)
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Critical NonGaussian
open Equator.Quiet.Profile.Insertion (Frame)

variable {m n : ℕ} {δ R M B C D β : ℝ} {F : ℕ → Frame}
    {X : ℕ → Observable} {z : ℕ → Fin m → Site} {y : Config 2 m}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {g : ℕ → Point 2 → ℝ} {f : Point 2 → ℝ}



theorem tracks.continuous (hg : tracks u g f) (hu : (u : Filter ℕ) ≤ atTop) :
    Continuous f := by
  have hv : Lattice.Varying u univ g f := fun x _ w hw => hg _ _ (hw.mono_right nhdsWithin_le_nhds)
  exact continuousOn_univ.mp (hv.continuous hu)

theorem closed (hu : (u : Filter ℕ) ≤ atTop) (hz : Tendsto (centers F z) u (𝓝 y))
    (he : ∀ᶠ i in u, Holes δ R M (centers F z i) (g i)) (hg : tracks u g f) :
    Holes δ R M y f := by
  obtain ⟨i, hi⟩ := he.exists
  have ha := tendsto_pi_nhds.mp hz
  have hb (x : Point 2) : Tendsto (fun i => g i x) u (𝓝 (f x)) :=
    hg _ _ tendsto_const_nhds
  refine ⟨hi.size, hi.positive, fun j k hjk => ?_, fun j x hx => ?_,
    fun x hx => ?_, (hg.continuous hu).measurable, fun x => ?_⟩
  · exact ge_of_tendsto ((ha j).dist (ha k)) (he.mono fun _ hi => hi.fixed hjk)
  · refine ge_of_tendsto ((ha j).dist tendsto_const_nhds) ?_
    filter_upwards [he, (hb x).eventually (eventually_ne_nhds hx)] with i hi h'
    exact hi.away j _ h'
  · obtain ⟨i, hi, h'⟩ := (he.and ((hb x).eventually (eventually_ne_nhds hx))).exists
    exact hi.support _ h'
  exact le_of_tendsto (hb x).abs (he.mono fun _ hi => hi.bound x)

def tilt (F : Frame) (X : Observable) (v : Fin m → Symbol) (z : Fin m → Site) (f : Point 2 → ℝ) :=
  ∫ σ, post F X v z σ * F.weight f σ ∂F.ν.toMeasure

theorem physical (A : Table u ν (time F) X) (v : Fin m → Symbol)
    (hu : (u : Filter ℕ) ≤ atTop) (hν : IsFreeBoundaryState betaChi ν)
    (hF : ∀ i, (F i).ν = ν) (ht : Tendsto (time F) u atTop)
    (hρ : ∀ᶠ i in u, 0 < (F i).ρ) (hr : Tendsto (fun i => (F i).ρ) u (𝓝 0))
    (hx : PowerPrice u (terminal ∘ time F) X 3) (hz : Tendsto (centers F z) u (𝓝 y))
    (he : ∀ᶠ i in u, Holes δ R M (centers F z i) (g i)) (hg : tracks u g f) :
    Tendsto (fun i => tilt (F i) (X i) v (z i) (g i)) u (𝓝 (value A v y f)) := by
  have hd := (closed hu hz he hg).size.1
  let w (i) := spread (F i).ρ (g i)
  have hw : tracks u w f :=
    hg.spread_limit hu (he.mono fun _ h => h.measurable) hρ hr
  have hf : ∀ᶠ i in u, Holes (δ/2) (R+1) M (centers F z i) (w i) := by
    filter_upwards [he, hρ, hr.eventually_le_const (half_pos hd)] with i hi hp hl
    have h' : Holes (2 * (δ/2)) R M (centers F z i) (g i) := by rwa [mul_div_cancel₀ _ two_ne_zero]
    exact h'.smoothed hp hl
  have hh := tilt_limit A v hF ht hz (closed hu hz hf hw) hf hw hu hν hρ hx
  obtain ⟨_, _, hp⟩ := hx
  refine hh.congr' ?_
  filter_upwards [he, hf, hρ, hp 1 one_pos] with i hi hi' hr' hX
  exact expand v (z i) hr' hX.1 hi.compact hi'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
