module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Dyadic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery.Candidate

/-! Passing the signed insertion test to a physical inverse orbit. All
limits use the same cofinal filter, so the family of smooth magnetic
test functions may be uncountable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read

open Critical MeasureTheory Filter
open NonGaussian (betaChi)
open QFTInfra.Foundation QFTInfra.CFT
open Thermal.Bond (Magnetic)
open Thermal.Bond.Single
open Stress (WardMoments magneticExtension)
open Stress.Insertion.Radial (Space flow BoundedOrbit)
open Stress.Multiple.Expansion.Window
open Planar.Recovery.Layer.Match.Sphere (Row)
open Equator.Rigid (normalizedKernel normalizedLaw line)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ : ℝ}
    {ι : Type} [Fintype ι] {A : Table ι} {s : Spacing}

open Planar.Recovery
open Critical.Interaction
open Planar.Recovery.Strong.Magnetic (info info_le info_mono)
open Planar.Recovery.Strong.Exterior (Cylinder)
open Planar.Recovery.Layer.Match.Sphere (unit)
open Barrier.Compact (Weak StrongOn Retained)
open Thermal.Bond (Vector D P D_pos norm_P probe direction)
open scoped BoundedContinuousFunction

variable {v w : Magnetic Q} {ρ K : ℝ} {p : Ultrafilter ℕ} {t : Spacing}
    {F : Thermal.Bond.Test} {hS : IsRawField S} {hu : ∀ i, 0 < u i}

open Thermal.Infrared
open Thermal.Infrared.Correlation (tick tick_unit)
open Equator.Rigid (Measured Growth normalized_regular)
open Equator.Law (dimension)
open Thermal.Dose.Recovery (candidate)
open Thermal.Dose.Leg (Geometry)

variable {R : ℕ → ℕ → Test →ₗ[ℝ] ℝ} {x z : space Q Δ} {X : ℕ → space Q Δ}
    {e : ℝ} {g : Geometry (normalizedKernel Q) Δ} {l : Filter ℕ} [l.NeBot]

theorem admissible (ha : Expansion.Admissible (vectorize Q Δ) R z)
    (hl : l ≤ atTop)
    (hr : ∀ j A, Tendsto (fun i => R j i A) l (𝓝 ⟪X j,vectorize Q Δ A⟫_ℝ)) (j : ℕ) :
    0 ≤ ⟪X j,z⟫_ℝ := by
  by_contra! hn
  let ε := -⟪X j,z⟫_ℝ / (‖X j‖ + 2)
  have he : 0 < ε := div_pos (neg_pos.mpr hn) (by positivity)
  obtain ⟨A,hA,hb⟩ := ha j ε he
  have hs := ge_of_tendsto (hr j A) (hb.filter_mono hl)
  have hc := (le_abs_self _).trans ((abs_real_inner_le_norm (X j) (vectorize Q Δ A - z)).trans
    (mul_le_mul_of_nonneg_left hA.le (norm_nonneg _)))
  rw [inner_sub_right] at hc
  have ht : ε * (‖X j‖ + 2) = -⟪X j,z⟫_ℝ := div_mul_cancel₀ _ (by positivity)
  linarith only [hs,hc,ht,he]

theorem source_of_readings
    (ha : Expansion.Leg g e (vectorize Q Δ) R)
    (hl : l ≤ atTop)
    (hr : ∀ j A, Tendsto (fun i => R j i A) l (𝓝 ⟪X j,vectorize Q Δ A⟫_ℝ))
    (hu : Wedge.Inverse (magneticExtension (normalizedKernel Q)) Δ ρ ρ x tick X)
    (hn : ∀ j, X j ∈ Thermal.Dose.Leg.Insert.neutral (normalizedKernel Q) Δ) :
    Wedge.Source g e ρ x ρ tick X := by
  refine ⟨hu,hn,?_,?_⟩
  · intro j
    obtain ⟨A,hA,ht⟩ := ha.unit
    rw [← hA]
    exact tendsto_nhds_unique (hr j A) ((ht j).mono_left hl)
  intro d y hy hd _
  have hp : ∀ Z, Expansion.Admissible (vectorize Q Δ) R Z → 0 ≤ ⟪y,Z⟫_ℝ := by
    intro Z hz
    refine ge_of_tendsto' (hy.inner (𝕜 := ℝ) (tendsto_const_nhds (x := Z))) fun j => ?_
    rw [real_inner_smul_left]
    exact mul_nonneg (Real.rpow_nonneg (tick_unit j).1.le d) (admissible hz hl hr j)
  refine ⟨⟨fun n b => hp _ (ha.word n b),fun n b c => (ha.insert n b c).read hp⟩,?_⟩
  obtain ⟨i,hi⟩ := ha.cross d
  refine ⟨i,hi.mono fun k hk b => ?_⟩
  obtain ⟨a,hb,he⟩ := hk b
  rw [← he y hd]
  exact hb.read hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read
end
