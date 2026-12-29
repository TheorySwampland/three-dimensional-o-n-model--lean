module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion.Lift

/-! Lift ordinary magnetic approximants to the radial tests for a heat
record. The lattice error is local to the exterior and measured in the
unconditioned second moment. -/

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

open Thermal.Infrared.Correlation (tick tick_unit)
open Equator.Rigid (Measured Growth normalized_regular)
open Equator.Law (dimension)
open Thermal.Dose.Recovery (candidate)
open Thermal.Dose.Leg (Geometry)

open Stress.Shear.Net.Window (Atom radial)
open Thermal.Infrared.Expansion (Lift)
open Thermal.Bond (Observable)
local notation "rad" => Thermal.Bond.width

variable {X Y : Observable} {n : ℕ} {x : space Q (dimension f Q)}

theorem Far.sub (hX : Far n s X) (hY : Far n s Y) : Far n s (X-Y) := by
  intro σ τ hh
  simp only [ContinuousMap.sub_apply,hX hh,hY hh]

theorem lift_atom (ν : Thermal.Bond.State) (hS : IsRawField S) (f : RealTest)
    (Q : FieldLaw 2) (hu : ∀ i, 0 < u i) (a : Atom) :
    Lift (vectorize Q (dimension f Q)) (form ν hS f Q hu)
      (fun j i => response ν (u i) (observation ν hS f Q (dimension f Q) (clock j) a (hu i)))
      (radial (normalizedKernel Q) (dimension f Q) a.val) := by
  simpa only [vectorize,form,measure,Finsupp.linearCombination_single,one_smul] using
    Lift.test (vectorize Q (dimension f Q)) (form ν hS f Q hu) (Finsupp.single a 1)

theorem lift_test (ν : Thermal.Bond.State) (hS : IsRawField S) (f : RealTest)
    (Q : FieldLaw 2) (hu : ∀ i, 0 < u i) (A : Test) :
    Lift (vectorize Q (dimension f Q)) (form ν hS f Q hu)
      (fun j i => response ν (u i) (sample ν hS f Q (dimension f Q) (clock j) (hu i) A))
      (vectorize Q (dimension f Q) A) := by
  simp only [sample_measure]
  exact Lift.test _ _ _

theorem lift (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : Realizes ν S f u Q) (hK : 0 < K)
    (hm : ∀ᶠ i in atTop, Retained ν ρ K (u i))
    (Y : ℕ → ℕ → Observable)
    (hY : ∀ j, ∀ᶠ i in atTop, Far (u i) (clock j) (Y j i))
    (ha : ∀ j, ∀ δ > (0:ℝ), ∃ A : Test,
      ‖vectorize Q (dimension f Q) A - x‖ < δ ∧ ∀ᶠ i in atTop,
      ‖vector ν (sample ν hS f Q (dimension f Q) (clock j) (h.pos i) A - Y j i)‖ < δ) :
    Lift (vectorize Q (dimension f Q)) (form ν hS f Q h.pos)
      (fun j i => response ν (u i) (Y j i)) x := by
  intro j ε hε
  let B := K * ((clock j).val/8)^(-ρ)
  have hp : 0 < (clock j).val/8 := div_pos (clock j).property (by norm_num)
  have hB : 0 < B := mul_pos hK (Real.rpow_pos_of_pos hp _)
  let δ := min ε (ε/B)
  have hδ : 0 < δ := lt_min hε (div_pos hε hB)
  obtain ⟨A,hA,hv⟩ := ha j δ hδ
  refine ⟨A,hA.trans_le (min_le_left ..),?_⟩
  have ht := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
    h.strict.tendsto_atTop).const_mul_atTop hp
  filter_upwards [hm,hY j,hv,ht.eventually_ge_atTop 4] with i hi hj hi' ht'
  have hn : 1 ≤ rad ((clock j).val/8) (u i) :=
    (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr ((one_mul _).trans_le ht')
  have hs := sample_far ν hS f Q (dimension f Q) (clock j) (h.pos i) A
  rw [form,← sample_measure,← response_sub]
  exact ((hs.sub hj).bound hν hi hn (tick_unit j).2).trans_lt
    ((lt_div_iff₀' hB).mp (hi'.trans_le (min_le_right ..)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read
end
