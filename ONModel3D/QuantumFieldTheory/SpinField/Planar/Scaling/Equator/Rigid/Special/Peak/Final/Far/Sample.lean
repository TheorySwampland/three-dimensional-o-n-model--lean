module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Visit.Fine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature.Moment

/-! Apply the physical visit estimates to the original scene on its common chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Scene

open Critical NonGaussian Real Filter Set Stress.Fixed
open Peak Peak.Curvature
open Equator.Quiet.Profile.Insertion (Frame)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
variable (s : Scene hν hS hp)

def sampleChart : s.Chart :=
  { s.initial.A with
    estimate := fun L R hL hO => s.initial.A.estimate L R hL fun t ht => (hO t ht).1
    pointwise := fun t L R P hP hL hO => s.initial.A.pointwise t L R P hP hL
      (hO.mono fun _ h x hx => (h x hx).1) }

def sampleTest : s.Correction :=
  s.sampleChart.correction (Classical.choice exists_cutoff) s.signal s.shift zero_lt_one

def Deep (Q : Sample → Prop) :=
  ∃ η > (0:ℝ), ∃ N : ℝ, ∀ z, s.Valid z → N ≤ z.depth → z.ν ≤ η → Q z

theorem deep {Q : Sample → Prop}
    (h : ∀ z : ℕ → Sample, (∀ i, Sample.Valid s.sampleTest (z i)) →
      Tendsto (Sample.depth ∘ z) atTop atTop → Tendsto (Sample.ν ∘ z) atTop (𝓝 0) →
      ∀ᶠ i in atTop, Q (z i)) : s.Deep Q := by
  obtain ⟨η,hη,N,hn⟩ := Frame.Visit.deep h
  refine ⟨η,hη,max N s.sampleTest.T,fun z hz ht hq => hn z ?_ ((le_max_left ..).trans ht) hq⟩
  exact ⟨hz.1,hz.1.2,hz.2.1,((le_max_right ..).trans ht).trans (min_le_left ..),hz.2.2⟩

theorem in_ultra {P : ℕ → Prop}
    (h : ∀ u : Ultrafilter ℕ, (u : Filter ℕ) ≤ atTop → ∀ᶠ i in u, P i) :
    ∀ᶠ i in atTop, P i :=
  le_principal_iff.mp (le_iff_ultrafilter.mpr fun u hu => le_principal_iff.mpr (h u hu))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Scene
end
