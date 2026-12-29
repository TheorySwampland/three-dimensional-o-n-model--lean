module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Absolute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Stable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Missing.Marker
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.MissingLimit

/-! The same estimate holds for a marked insertion by expanding its
fixed one-letter partition before comparing successive volumes. -/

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

open Restart.Layer (shiftMap)
variable [DecidableEq ι]

theorem point_stable (he : Screen e) (hh : Homogeneous q) (h₀ : h 0 = 0)
    (f v : regular hk) (d : ι →₀ ℕ) : Stable (point e hh h₀ f v d) := by
  refine ⟨fun x => ?_,point_changes he hh h₀ f v d⟩
  have hr (n : ℕ) : n ≤ id n ∧ id n ≤ n+1 := ⟨le_rfl,Nat.le_succ _⟩
  have hp := point_plain e hh h₀ id hr f v d x
  dsimp only at hp
  refine (congrArg Moderate hp).mp ?_
  exact restrict_moderate _ (bracket_moderate cubes.box (finite_moderate hh e h₀)
    (Moderate.const f) (moved_moderate hk hh x v) d)

theorem stable_marked (he : Screen e) (hh : Homogeneous q) (h₀ : h 0 = 0)
    (i : Site) (f v : regular hk) (d : ι →₀ ℕ) :
    Stable (fun n x => if x ∈ box (combine n r) then
      marked (finiteWeights e h h₀ n) i (cubes.box n) f (shiftMap hk hh x v) d
      else 0) := by
  have hs := Stable.sum univ
    (fun (a : ↥({i} : Finset Site) → A) n x =>
      times (marker e i a) (point e hh h₀ (times (undoLetter e i a) f) v d n x))
    (fun a _ => (Stable.fixed (Close.refl (fun _ => marker e i a))).product
      (point_stable he hh h₀ _ v d))
  refine hs.congr (.of_forall fun n x => ?_)
  by_cases hx : x ∈ box (combine n r)
  · simp only [point,ite_eq_left hx,marked]
  have hz (z : regular hk) : times z 0 = 0 := map_zero (multiply z)
  simp only [point,ite_eq_right hx,hz,sum_const_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation
end
