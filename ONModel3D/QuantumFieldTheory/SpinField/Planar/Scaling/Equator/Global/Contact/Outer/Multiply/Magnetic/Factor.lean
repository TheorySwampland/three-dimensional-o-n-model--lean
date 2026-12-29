module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Magnetic.Complex

/-! Separate the conditional matrix element on the rim from the
indicator of the incoming label. The rim coefficient is bounded
irrespective of the number of physical digits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

namespace Rows

open Filter Matrix UniqueCFT.Entropy Loop.Time.Light
open Equator.Plane (Bit block layer)
open scoped Matrix.Norms.L2Operator Topology

open MeasureTheory
open Equator.Plane.Bridge (Config)
open Entry (Head Rim rim)

variable (ν : ProbabilityMeasure Config) {A P : Sites} (ha : ∀ i, A i ⊆ P i)
    (k : ℕ → ℕ) {I : Type} [DecidableEq I] (a : ∀ i, Head (A i) (P i) (k i) → I)
    {r : ℝ} (T : Table (low A k)) (i j : I)

local notation "Pattern" => UniqueCFT.Entropy.Pattern

def rimCoefficient (r : ℝ) (p : Index) (u : Rim (A p.1) (P p.1) (k p.1)) : ℂ :=
  insertionCoefficient ν (k p.1) (a p.1) r (T.matrix p) u i j

def coefficientWeight (r : ℝ) (p : Index) (w : Pattern (low P k p)) : ℂ :=
  rimCoefficient ν k a T i j r p
    (Mutual.subsetSplit (Equator.Plane.block_mono (le_refl (k p.1)) (ha p.1)) w).2

theorem coefficientWeight_read (r : ℝ) (p : Index) (σ : Config) :
    coefficientWeight ν ha k a T i j r p (Entry.observe (low P k p) σ) =
      rimCoefficient ν k a T i j r p (rim (A p.1) (P p.1) (k p.1) σ) := rfl

def coefficientTable (hr : 0 < r) : Table (low P k) where
  matrix p := diagonal (coefficientWeight ν ha k a T i j r p)
  bounded := by
    obtain ⟨C,hC⟩ := T.bounded
    refine ⟨C / r / r,fun p => ?_⟩
    rw [l2_opNorm_diagonal]
    have hC₀ := (norm_nonneg (T.matrix p)).trans (hC p)
    have h₀ := div_nonneg (div_nonneg hC₀ hr.le) hr.le
    refine (pi_norm_le_iff_of_nonneg h₀).mpr fun w => ?_
    unfold coefficientWeight rimCoefficient
    exact (norm_insertionCoefficient_le ν _ _ hr _ _ _ _).trans
      (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (hC p) hr.le) hr.le)

set_option maxHeartbeats 600000 in
theorem factor_read (hr : 0 < r) {U : Ultrafilter ℕ} {V : Ultrafilter Index}
    (hv : (V : Filter Index) ≤ mesh U) :
    (factorTable ν ha k a hr T i j).read V =
      (coefficientTable ν ha k a T i j hr).read V * (maskTable ha k a i).read V := by
  refine Table.read_mul ((fit hv P k).mono fun _ hp => (low_bits hp.1).trans hp.2) ?_
  intro p
  simp only [factorTable,coefficientTable,maskTable,diagonal_mul_diagonal]
  rfl

end Rows

namespace Magnetic

open MeasureTheory Loop.Time.Light Loop.Time.Light.Recover Filter Set
open Equator.Plane.Bridge (Config)
open Recovery.Plane.Hole (Reading)
open Recovery.Separation.Transfer (Square)
open scoped Topology

open UniqueCFT.Entropy
open Equator.Plane (block)
open Recovery.Plane.Contact.Interior (Expands)
open Recovery.Plane.Contact (sampledInformation)
open Rows (varying)
open Redraw (flag)

local notation "Pattern" => UniqueCFT.Entropy.Pattern

open Critical StatisticalMechanics
open NonGaussian (betaChi)
open Recovery.Plane (Realization space project)
open Recovery.Strong.Mesh (field)
open Recovery.Plane.Footprint (completed patchGerm)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open UniqueCFT.Entropy.Kosaki (complexVector complexVector_mem)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {g : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π g (fun i => field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Index} (hv : (V : Filter Index) ≤ mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "realize" => Loop.Time.Light.Plane.realize hν hv (ht.mono_left hu)
local notation "vac" => Loop.Time.Light.Plane.origin hν hv (ht.mono_left hu)
local notation "mag" => Recovery.Plane.Embedding.j r hν hS ha hl hn hu hv ht he

local notation "compacts" => Loop.Time.Light.Plane.compactNet hν hv (ht.mono_left hu)
local notation "locals" => Loop.Time.Light.Plane.localNet hν hv (ht.mono_left hu)

variable {A M : VonNeumannAlgebra (Loop.Time.Light.Plane.Hilbert hν hv (ht.mono_left hu))}
    {D E : Set ℂ}

include hS ha hl hn he in
set_option maxHeartbeats 1000000 in
theorem factor (hi : Expands r) (hD : Sweep.Window D) (ho : IsOpen E)
    (hDE : closure D ⊆ E) (hcyc : Dense {y | ∃ R ∈ A, y = R vac})
    (hc : compacts E ≤ A.commutant) (hm : Cover locals E M)
    {Q : Rows.Sites} (hq : ∀ i, Q i ⊆ sites t alignedPose D i)
    {I : Type} [DecidableEq I] {L : Field 2 → I}
    (hL : ∀ j, MeasurableSet (L ⁻¹' {j})) (k : ℕ → ℕ)
    (b : ∀ i, Entry.Head (Q i) (sites t alignedPose D i) (k i) → I)
    (hs : Rows.Strong (A := Q) (P := sites t alignedPose D) (k := k) ρ π g L b)
    {u : ℝ} (hr : 0 < u) (T : Rows.Table (Rows.low Q k)) (i j : I)
    (hf : ComplexScalar ρ μ π g V (fun p σ => Rows.rimCoefficient ν k b T i j u p
      (Entry.rim (Q p.1) (sites t alignedPose D p.1) (k p.1) σ))) :
    Reduces realize M ((Rows.factorTable ν hq k b hr T i j).read V) := by
  rw [Rows.factor_read ν hq k b T i j hr hv]
  exact (complex r hν hS ha hl hn hu hv ht he hi hD ho hDE hcyc hc hm k
    (Rows.coefficientTable ν hq k b T i j hr) (Rows.coefficientWeight ν hq k b T i j u)
    (fun _ => rfl) hf).mul
      (mask r hν hS ha hl hn hu hv ht he hi hD ho hDE hcyc hc hm hq hL k b hs i)

end Magnetic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
