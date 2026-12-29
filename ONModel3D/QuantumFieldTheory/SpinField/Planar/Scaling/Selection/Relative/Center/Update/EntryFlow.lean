module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Update.PathDensity

/-! At each letter the unnormalized strong coefficient curve solves the multiplicative velocity equation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MvPowerSeries Reference.Action Reference.Action.Series
open Letter Letter.Center Meet.Reading.Orbit.Insertion Meet.Reading.Orbit.Insertion.Variation
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {B : Channel (width m) A}
    {hB : B.push q = q} {e : Estimates hB} {hh : Homogeneous q}
    {T : Series ι (regular hB) → (ι →₀ ℕ) → Module.End ℝ (regular hB)}
    {h : Series ι (regular hB)} {h₀ : Series.term 0 h = 0} {i : Site}

open Meet.Restart.Layer (block gradient)

theorem radial_numerator (h₀ : Series.term 0 h = 0)
    (hp : ∀ d f, Radial d.degree (fun s => T (Center.scale s h) d f))
    (x : ↥({i} : Finset Site) → A) (d : ι →₀ ℕ) :
    Radial d.degree (fun s => numeratorRow e hh T h h₀ i x s d) := by
  let u := pathPotential e hh T h i
  have hu : ∀ s, u s 0 = 0 := by
    intro t
    unfold u pathPotential
    rw [path_origin h₀,map_zero]
  have hr (c) : Radial c.degree (fun s => u s c) :=
    (path_radial h₀ hp (block hB hh) c).map (gradient hh e i)
  exact (boltzmann_radial e u hu hr d).map (numeratorLetter e i x)

theorem velocity_numerator (h₀ : Series.term 0 h = 0)
    (hp : ∀ d f, Radial d.degree (fun s => T (Center.scale s h) d f))
    (x : ↥({i} : Finset Site) → A) (t : ℝ) :
    (fun d => velocity (fun s => numeratorRow e hh T h h₀ i x s d) t) =
      convolve (numeratorRow e hh T h h₀ i x t) (pathScore e hh T h i x t) := by
  let u := pathPotential e hh T h i
  have hu : ∀ s, u s 0 = 0 := by
    intro t
    unfold u pathPotential
    rw [path_origin h₀,map_zero]
  have hr (c) : Radial c.degree (fun s => u s c) :=
    (path_radial h₀ hp (block hB hh) c).map (gradient hh e i)
  have hV (c) : velocity (fun s => u s c) t =
      gradient hh e i (drift T h (block hB hh) t c) := by
    have hm := (path_radial h₀ hp (block hB hh) c).velocity_map (gradient hh e i) t
    rw [path_velocity hp] at hm
    exact hm
  ext d : 1
  have he := (boltzmann_radial e u hu hr d).velocity_map (numeratorLetter e i x) t
  rw [boltzmann_velocity e u hu hr,map_sum] at he
  refine he.trans ?_
  rw [convolve,Finsupp.sum_antidiagonal_swap d
    (fun j k => times (numeratorRow e hh T h h₀ i x t j) (pathScore e hh T h i x t k))]
  refine sum_congr rfl fun a _ => ?_
  rw [hV,times_comm,numerator_product]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
