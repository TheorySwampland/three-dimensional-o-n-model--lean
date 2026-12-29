module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Algebra

/-! Recover the two connected comparisons by alternating over the
empty shells. The second test may move with the volume and the
exterior comparisons may differ at consecutive stages. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation

open Reference Reference.LocalTest MeasureTheory Filter Finset
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {r : ℕ} {K : Channel (width r) A} {hk : K.push q = q}
    {e : Estimates hk} {n j k N : ℕ}

open Recovery.Layer.Band.Tree (combine)
open Restart.Layer (potential potential_zero)

variable {ι : Type*} {h : Row ι hk}

variable [DecidableEq ι] {i : Fin (k+1)} {R : Finset (Fin (k+1))}
    {f g : ℕ → regular hk}

variable {U : Finset (Fin (k+1))} {d : ι →₀ ℕ}

theorem both_inside (s t : Stage ι hk) (he : Screen e) (hh : Homogeneous q) (h₀ : h 0 = 0)
    (hU : d.degree < U.card) (hu : ∀ i ∈ U, Early i)
    (hf : Moderate f) (hf' : ∀ i ∈ U, Inside (innerBox r i) f)
    (hg : Moderate g) (hg' : ∀ i ∈ U, Inside (innerBox r i) g) :
    let W := (∅ : Finset (Fin (k+1)))
    Close (bracket (cut s e h₀ W) s.window f g d) (bracket (cut t e h₀ W) t.window f g d) := by
  intro W
  let F (u : Stage ι hk) (V : Finset (Fin (k+1))) := bracket (cut u e h₀ V) u.window f g d
  refine close_empty (f := F s) (g := F t) hU (degree s e h₀ k f g d)
    (degree t e h₀ k f g d) ?_
  rintro R hR ⟨i,hi⟩
  have h₁ := hR hi
  have hb (u : Stage ι hk) := shared u he hh h₀ hi (hu i h₁) hf (hf' i h₁) hg (hg' i h₁) d
  exact (hb s).trans (hb t).symm

theorem outside (s : Stage ι hk) (he : Screen e) (hh : Homogeneous q) (h₀ : h 0 = 0)
    (hU : d.degree < U.card) (hu : ∀ i ∈ U, Early i)
    (hf : Moderate f) (hf' : ∀ i ∈ U, Inside (innerBox r i) f)
    (hg : Moderate g) (hg' : ∀ i ∈ U, Away i g) :
    Small (bracket (cut s e h₀ (∅ : Finset (Fin (k+1)))) s.window f g d) := by
  let F (V : Finset (Fin (k+1))) := bracket (cut s e h₀ V) s.window f g d
  have hz : Close (F ∅) 0 := by
    refine close_empty (f := F) (g := fun _ => 0) hU (degree s e h₀ k f g d)
      (fun _ => Degree.const _ _) ?_
    rintro R hR ⟨i,hi⟩
    have h₁ := hR hi
    rw [Close,sub_zero]
    exact divided s he hh h₀ hi (hu i h₁) hf (hf' i h₁) hg (hg' i h₁) d
  rwa [Close,sub_zero] at hz

theorem trim (s : Stage ι hk) (hh : Homogeneous q) (e : Estimates hk) (h₀ : h 0 = 0)
    (k : ℕ) {f' g' : ℕ → regular hk} (hf : Moderate f) (hg : Moderate g)
    (hf' : Close f f') (hg' : Close g g') (d : ι →₀ ℕ) :
    let W := (∅ : Finset (Fin (k+1)))
    Close (bracket (exponential e (s.full h) (s.full_zero h₀)) s.window f g d)
      (bracket (cut s e h₀ W) s.window f' g' d) := by
  intro W
  have hm := s.full_bound hh h
  exact bracket_close s.window (moderate_entry e (s.full_zero h₀) hm) hf hg
    (close_entry e (s.full_zero h₀) (s.masked_zero h₀ W) hm (s.trim hh h k)) hf' hg' d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation
