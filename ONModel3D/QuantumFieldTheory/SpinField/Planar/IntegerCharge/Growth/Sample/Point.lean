module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Value
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Bound.Basic

/-! The separated two-site value agrees with the first collision reading.
On a tail of calibrated radii the positive axial site is exactly one
unit from the origin in physical coordinates. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample

open Critical NonGaussian Filter Scaling Scaling.Collision QFTInfra.Foundation
open Scaling.FirstZero.Orbit
open Scaling.FirstZero.Return (Tail)
open Pole (tip tip_coord tip_ne_zero)
open scoped Topology

variable {ν : History.State} {z : UnitFn} {S : LatticeFamily} {μ : FieldLaw 2} {U : Tail}

theorem point (h : Snapshot ν S z μ U) {x y : Point 2} (hxy : x ≠ y)
    {ι : Type} {L : Filter ι} {v : ι → ℕ} (hv : Tendsto v L (U.val : Filter ℕ))
    {i j : ι → Site} (hi : Tendsto (fun a => Harmonic.Spatial.point (v a) (i a)) L (𝓝 x))
    (hj : Tendsto (fun a => Harmonic.Spatial.point (v a) (j a)) L (𝓝 y)) :
    Tendsto (fun a => Ring.link ν z (v a) (i a) (j a)) L (𝓝 (reading μ 1 x y)) := by
  let X (_ : Fin 1) := x
  let Y (_ : Fin 1) := y
  have hinj : Function.Injective (Sum.elim X Y) := by
    rw [Sum.elim_injective]
    exact ⟨fun _ _ _ => Subsingleton.elim .., fun _ _ _ => Subsingleton.elim ..,
      fun _ _ => hxy⟩
  have he : kernel U ν z X Y = reading μ 1 x y := by
    obtain ⟨f,hf⟩ := Split.exists_concentrates x
    obtain ⟨g,hg⟩ := Split.exists_concentrates y
    have ht := tendsto_moment_of_concentrates_on h hinj
      (f := fun _ => f) (g := fun _ => g) (fun _ => hf) (fun _ => hg)
    exact Complex.ofReal_injective (tendsto_nhds_unique ht
      (h.mixed_reading 1 hxy (fun _ => f) (fun _ => g) (fun _ => hf) (fun _ => hg)))
  let u (a : ι) := Sum.elim (fun _ : Fin 1 => i a) (fun _ : Fin 1 => j a)
  have hu : Harmonic.Spatial.Lift L v u (Sum.elim X Y) := by
    rintro (_|_)
    · exact hi
    · exact hj
  rw [← he]
  refine (tendsto_read_on h hinj hv hu).congr fun a => ?_
  simp only [Spot.read, Spot.signs, u, Spot.value_sum, List.ofFn_const, List.replicate_one]
  exact Cloud.site_pair h.free z (v a) (i a) (j a)

theorem one {E : Set ℕ} (hz : Calibrated ν z E) (h : Snapshot ν S z μ U)
    (he : E ∈ U.val) : unitReading μ 1 = 1 := by
  let i (n : ℕ) : Site := Pi.single 0 ((2^n : ℕ) : ℤ)
  have hi (n : ℕ) : Harmonic.Spatial.point n (i n) = tip := by
    funext k
    by_cases hk : k = 0 <;> simp [Harmonic.Spatial.point_apply, i, tip_coord, hk]
  have hj (n : ℕ) : Harmonic.Spatial.point n 0 = 0 := by
    funext k
    simp [Harmonic.Spatial.point_apply]
  have ht := point h tip_ne_zero (v := id) tendsto_id (i := i) (j := fun _ => 0)
    (tendsto_const_nhds.congr fun n => (hi n).symm)
    (tendsto_const_nhds.congr fun n => (hj n).symm)
  rw [unitReading, reading_comm]
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  have hu : ∀ᶠ n in (U.val : Filter ℕ), n ∈ E := he
  filter_upwards [hu, hz.axis.filter_mono U.property] with n hn ha
  rw [Ring.link, sub_zero]
  exact (ha hn).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample
