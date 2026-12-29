module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Sharp.Cost
import Mathlib.Order.Filter.Curry

/-! Test the highest radial component on the same original rows. The
lattice limit is taken first at each fixed radius. The resulting bound
on exterior errors uses the exponent of this component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word

open Critical Critical.Interaction MeasureTheory Filter
open NonGaussian (betaChi)
open QFTInfra.Foundation QFTInfra.CFT
open Thermal.Bond.Single
open Stress (magneticExtension)
open Stress.Multiple.Expansion.Window
open Stress.Shear.Net.Window (Atom radial radial_eq interior_of_valid)
open Equator.Rigid (normalizedKernel)
open Equator.Law (dimension)
open Thermal.Dose.Neutral.Fourier (Label cosine product leg)
open Thermal.Dose.Leg (Geometry)
open scoped Topology InnerProductSpace ComplexConjugate

variable {ν : Thermal.Bond.State} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ : ℝ}
    {m k : ℕ} {g : Fin m → RealTest} {s : Spacing}

open Thermal.Infrared hiding sample
open Thermal.Bond (D D_pos)
open NonGaussian.Threshold (betaChi_pos)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram

variable {n : ℕ}

local notation "rad" => Thermal.Bond.width

open Thermal.Infrared.Correlation (tick tick_unit)
open Thermal.Dose.Neutral.Fourier (Cut)
open Equator.Rigid (Measured normalized_regular Growth normalizedLaw)
open Barrier.Compact (Retained)

variable {p : Ultrafilter ℕ} {d ρ K C : ℝ} {hS : IsRawField S} {hu : ∀ i, 0 < u i}
    {y : space Q Δ} {sc : Scales Q Δ} {Z : ℕ → space Q Δ}

def ladder (p : Ultrafilter ℕ) := (atTop : Filter ℕ).curry (p : Filter ℕ)

instance (p : Ultrafilter ℕ) : (ladder p).NeBot := by
  constructor
  intro he
  have hu : ∀ᶠ _ in ladder p, False := by simp [he]
  obtain ⟨_,h⟩ := (eventually_curry_iff.mp hu).exists
  exact h.exists.choose_spec

def reading (ν : Thermal.Bond.State) (hS : IsRawField S) (f : RealTest) (Q : FieldLaw 2)
    (hu : ∀ i, 0 < u i) (d : ℝ) (A : Test) (r : ℕ × ℕ) : ℝ :=
  (tick r.1)^d * form ν hS f Q hu r.1 r.2 A

def Reached (ν : Thermal.Bond.State) (hS : IsRawField S) (f : RealTest)
    (Q : FieldLaw 2) (hu : ∀ i, 0 < u i) (p : Ultrafilter ℕ) (d : ℝ)
    (x : space Q (dimension f Q)) : Prop :=
  ∀ A : Test, Tendsto (reading ν hS f Q hu d A) (ladder p)
    (𝓝 ⟪x,vectorize Q (dimension f Q) A⟫_ℝ)

theorem reached (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0) (h : Realizes ν S f u Q)
    (hk : (p : Filter ℕ) ≤ atTop) (hp : Collision.HasProducts (normalizedLaw Q))
    (hm : ∀ᶠ i in p, Retained ν ρ K (u i))
    {sc : Scales Q (dimension f Q)}
    {x : space Q (dimension f Q)} {Z : ℕ → space Q (dimension f Q)}
    (hZ : ∀ j, Reader ν hS f h.pos p sc (clock j) (Z j))
    (hy : Tendsto (fun j => (tick j)^d • Z j) atTop (𝓝 x)) :
    Reached ν hS f Q h.pos p d x := by
  intro A
  let y := vectorize Q (dimension f Q) A
  have hl := hy.inner (𝕜 := ℝ) (tendsto_const_nhds (x := y))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  refine eventually_curry_iff.mpr ?_
  filter_upwards [Metric.tendsto_nhds.mp hl _ (half_pos hε)] with j hj
  have ht := ((hZ j).measures hν hS hf h hk hp hm (tick_unit j).2 A).const_mul ((tick j)^d)
  rw [← real_inner_smul_left] at ht
  filter_upwards [Metric.tendsto_nhds.mp ht _ (half_pos hε)] with i hi
  exact (dist_triangle _ ⟪(tick j)^d • Z j,y⟫_ℝ _).trans_lt
    ((add_lt_add hi hj).trans_eq (add_halves ε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
