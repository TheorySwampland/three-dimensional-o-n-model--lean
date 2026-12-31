module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Reading
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The compact pair depends affinely on the length at the second endpoint. Use the finite aperture formulas before the two shrinking limits. -/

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
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {F : ℕ → Frame} {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {H C : ℝ}

    {f g ω : Point 2 → ℝ} {y : Point 2} {M s d b σ R K J : ℝ}
    {N m : ℕ} {z : ℕ → Site}


open Cloud (fixedPair shrinking combined coefficientValue)
open Optics (window_tracks window_varies)

theorem fixed_limit (h : Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (time F) (Reference.reading F a))
    (t : Test f ω H 0) (hy : y ≠ 0) :
    Tendsto (fixedPair A φ f ω 0 y) shrinking (𝓝 (compactPair A φ f ω 0 y)) := by
  let z i := Lattice.siteAt (F i) y
  have hz : Tendsto (fun i => (F i).position (z i)) u (𝓝 y) :=
    Lattice.position_limit (F := F) h.setup.top tendsto_const_nhds
  obtain ⟨B,hB⟩ := t.whole.applied (fun x => (t.bounded x).1)
  have he : ∀ᶠ i in u, Decay.Applied B (Optics.window f i) := .of_forall hB
  have ht := window_tracks h.setup.large t.smooth.continuous
  have hb : ∀ᶠ i in u, l i ≤ l i := .of_forall fun _ => le_rfl
  obtain ⟨_,_,_,_,hP,hX,hY⟩ := Decay.endpoints h he ht hz hy
    (w := fun _ => ω) (ω := ω) tendsto_const_nhds ((t.continuous.tendsto _).comp hz)
    (window_varies h.setup.large t.smooth (p := 0) (x := 0) tendsto_const_nhds)
    (window_varies h.setup.large t.smooth hz) hb h.hole hb h.hole
  exact (Decay.convergence A h.setup he ht hz hy hP hX hY).2

theorem Test.relength (t : Test f ω H y) (hg : Continuous g) (h₀ : |g y| ≤ H) :
    Test f g H y :=
  ⟨t.whole,t.bounded,t.smooth,hg,t.size,h₀,t.varies⟩

theorem Test.zero (t : Test f ω H y) : Test f 0 H y :=
  t.relength continuous_zero (by simp only [Pi.zero_apply,abs_zero]; linarith only [t.size])

theorem length (h : Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (time F) (Reference.reading F a))
    (t : Test f ω H 0) (hy : y ≠ 0) (hw : ω 0 = 0)
    (hg : Continuous g) (h₀ : g 0 = 0) (h₁ : g y = 1) :
    compactPair A φ f ω 0 y - compactPair A φ f 0 0 y =
      ω y * (compactPair A φ f g 0 y - compactPair A φ f 0 0 y) := by
  have hx := fixed_limit h A t.zero hy
  have hx' := fixed_limit h A (t.relength hg (by rw [h₀,abs_zero]; linarith only [t.size])) hy
  refine tendsto_nhds_unique ((fixed_limit h A t hy).sub hx)
    (((hx'.sub hx).const_mul (ω y)).congr fun q => ?_)
  simp only [fixedPair,combined,coefficientValue,h₀,h₁,hw,Pi.zero_apply]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
