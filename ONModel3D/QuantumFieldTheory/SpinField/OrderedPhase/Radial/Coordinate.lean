module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Split
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Two
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Three
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Four
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Rotor

/-! Coordinate blocks for the radial readings in continuity/small.md, lines 25–35.
The two blocks start at coordinates zero and one in each dimension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

open MeasureTheory ProbabilityTheory Critical.AxialComparison StatisticalMechanics.PhaseDiagram

def signs : Sector where
  Ω := Bool
  μ := uniformOn (Set.univ : Set Bool)
  dir := signDir
  cont := continuous_signDir
  unit := pair_signDir_self
  good := by
    classical
    intro V E _ _ x y J h hJ hh
    exact sign_direction x y hJ hh

def rotors : Sector where
  Ω := Circle
  μ := XY.uniform
  dir := rotorDir
  cont := continuous_rotorDir
  unit := pair_rotorDir_self
  good := by
    intro V E _ _ x y J h hJ hh
    exact rotor_direction x y hJ hh

theorem proj_singleton {N : ℕ+} (i : Fin N) (s t : Spin N) :
    proj {i} s t = s.val i * t.val i := by
  rw [proj, Finset.sum_singleton]

theorem proj_pair {N : ℕ+} {i j : Fin N} (hij : i ≠ j) (s t : Spin N) :
    proj {i, j} s t = s.val i * t.val i + s.val j * t.val j := by
  rw [proj, Finset.sum_pair hij]

theorem proj_four (s t : Spin 4) :
    proj {0, 2} s t = s.val 0 * t.val 0 + s.val 2 * t.val 2 :=
  proj_pair (by decide) s t

def splitTwo : Split ({0} : Finset (Fin (2 : ℕ+))) 0 1 where
  P := signs
  Q := signs
  prior := amplitudePrior
  coord := twoCoord
  cont := continuous_twoCoord
  left := by
    intro s t
    rw [proj_singleton 0 s t]
    simp [twoCoord, pair]
  right := by
    intro s t
    rw [show ({0} : Finset (Fin (2 : ℕ+)))ᶜ = {1} by decide, proj_singleton 1 s t]
    simp [twoCoord, pair]
  fst := fun _ => rfl
  snd := fun _ => rfl
  law := two_split

def splitThree : Split ({0} : Finset (Fin (3 : ℕ+))) 0 1 where
  P := signs
  Q := rotors
  prior := threePrior
  coord := threeCoord
  cont := continuous_threeCoord
  left := by
    intro s t
    rw [proj_singleton 0 s t]
    simp [threeCoord, pair]
  right := by
    intro s t
    rw [show ({0} : Finset (Fin (3 : ℕ+)))ᶜ = {1, 2} by decide,
      proj_pair (by decide)]
    rfl
  fst := fun _ => rfl
  snd := fun _ => rfl
  law := three_split

def splitFour : Split ({0, 2} : Finset (Fin (4 : ℕ+))) 0 1 where
  P := rotors
  Q := rotors
  prior := fourPrior
  coord := fourCoord
  cont := continuous_fourCoord
  left := fun s t => (proj_four s t).symm
  right := by
    intro s t
    rw [show ({0, 2} : Finset (Fin (4 : ℕ+)))ᶜ = {1, 3} by decide,
      proj_pair (by decide)]
    rfl
  fst := fun _ => rfl
  snd := fun _ => rfl
  law := four_split

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
end
end
