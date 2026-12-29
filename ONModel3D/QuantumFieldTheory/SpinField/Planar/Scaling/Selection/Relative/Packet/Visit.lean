module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Visit
import Mathlib.Tactic.Positivity

/-! Select one tolerance before the channel is chosen. Visits at
this tolerance give both the spatial tail of powers of the block and
the strong posterior limits for every centered formal input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet

open Reference MeasureTheory NonGaussian Meet Meet.Reading Meet.Reading.Orbit
open Meet.Restart.Layer (advance)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    {hc : Mixing.Interior K}

omit [Nonempty A] in
theorem relax {δ ε : ℝ} (h : Restart.Tagged.Visits ν δ hc q) (he : δ ≤ ε) :
    Restart.Tagged.Visits ν ε hc q := by
  intro t j hj N hN
  obtain ⟨c,L,Q,hq,hs⟩ := h t j hj N hN
  exact ⟨c,L,Q,hq,hs.mono fun _ hi v hv => (hi v hv).trans he⟩

theorem signal (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
      {m : ℕ} {K : Channel (width m) A} {q : Letters A}
      (hc : Mixing.Interior K) (hk : K.push q = q) (hh : Homogeneous q) (e : Estimates hk),
      Restart.Tagged.Visits ν δ hc q → SpatialTail (advance hh e) ∧ Insertion.Screen e := by
  obtain ⟨δ,hδ,hs⟩ := Window.spatial hν
  obtain ⟨ε,hε,ht⟩ := Insertion.from_visits hν
  refine ⟨min δ ε,lt_min hδ hε,?_⟩
  intro A _ _ _ _ m K q hc hk hh e hv
  obtain ⟨H,s,C,h₀,h₁,h₂,h₃⟩ := hs hc hk hh e (relax hv (min_le_left _ _))
  exact ⟨⟨H,s,(width m:ℝ)^3,C,h₀,h₁,by positivity,h₂,h₃⟩,
    ht hc hk e (relax hv (min_le_right _ _))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet
end
