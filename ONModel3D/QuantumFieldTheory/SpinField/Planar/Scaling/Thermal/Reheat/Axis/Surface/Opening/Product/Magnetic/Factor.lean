module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Magnetic.Complex
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Rows.Sandwich

/-! Separate the conditional matrix element on the rim from the
indicator of the incoming label. The rim coefficient is bounded
irrespective of the number of physical digits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Rows

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Equator.Contact.Outer Equator.Contact.Outer.Multiply
open Equator.Loop.Time.Light
open UniqueCFT.Entropy
open Matrix
open Equator.Contact.Outer.Multiply.Rows
open Equator.Plane (block)
open scoped Matrix.Norms.L2Operator
open Entry (Head Rim rim)
open scoped Topology

variable (β : ℕ → Band) {A P : Sites} (ha : ∀ i, A i ⊆ P i)
    (k : ℕ → ℕ) {I : Type} [DecidableEq I] (a : ∀ i, Head (A i) (P i) (k i) → I)
    {r : ℝ} (T : Table (low A k)) (i j : I)

local notation "Pattern" => UniqueCFT.Entropy.Pattern

def rimCoefficient (r : ℝ) (p : Index) (u : Rim (A p.1) (P p.1) (k p.1)) : ℂ :=
  insertionCoefficient (XY.freeState (β p.1)) (k p.1) (a p.1) r (T.matrix p) u i j

def coefficientWeight (r : ℝ) (p : Index) (w : Pattern (low P k p)) : ℂ :=
  rimCoefficient β k a T i j r p
    (Mutual.subsetSplit (Equator.Plane.block_mono (le_refl (k p.1)) (ha p.1)) w).2

theorem coefficientWeight_read (r : ℝ) (p : Index) (σ : Config) :
    coefficientWeight β ha k a T i j r p (Entry.observe (low P k p) σ) =
      rimCoefficient β k a T i j r p (rim (A p.1) (P p.1) (k p.1) σ) := rfl

def coefficientTable (hr : 0 < r) : Table (low P k) where
  matrix p := diagonal (coefficientWeight β ha k a T i j r p)
  bounded := by
    obtain ⟨C,hC⟩ := T.bounded
    refine ⟨C / r / r,fun p => ?_⟩
    rw [l2_opNorm_diagonal]
    have hC₀ := (norm_nonneg (T.matrix p)).trans (hC p)
    have h₀ := div_nonneg (div_nonneg hC₀ hr.le) hr.le
    refine (pi_norm_le_iff_of_nonneg h₀).mpr fun w => ?_
    unfold coefficientWeight rimCoefficient
    exact (norm_insertionCoefficient_le (XY.freeState (β p.1)) _ _ hr _ _ _ _).trans
      (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (hC p) hr.le) hr.le)

set_option maxHeartbeats 600000 in
theorem factor_read (hr : 0 < r) {U : Ultrafilter ℕ} {V : Ultrafilter Index}
    (hv : (V : Filter Index) ≤ mesh U) :
    (factorTable β ha k a hr T i j).read V =
      (coefficientTable β ha k a T i j hr).read V * (maskTable ha k a i).read V := by
  refine Table.read_mul ((fit hv P k).mono fun _ hp => (low_bits hp.1).trans hp.2) ?_
  intro p
  simp only [factorTable,coefficientTable,maskTable,diagonal_mul_diagonal]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Rows
end

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Magnetic

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Equator.Contact.Outer Equator.Contact.Outer.Multiply
open Equator.Loop.Time.Light
open UniqueCFT.Entropy
open Set
open Equator.Loop.Time.Light.Recover
open Equator.Contact.Outer.Multiply.Magnetic
open Recovery.Strong.Mesh (field)
local notation "Pattern" => UniqueCFT.Entropy.Pattern
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {g : Ξ → Field 2}
    {β : ℕ → Band} {S : LatticeFamily} {z : ℕ → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ β μ π g (fun i => field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (hR : Reheat.Realization S β a z μ)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Index} (hv : (V : Filter Index) ≤ mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "realize" => Surface.Plane.realize β hv (ht.mono_left hu)
local notation "vac" => Surface.Plane.origin β hv (ht.mono_left hu)

local notation "compacts" => Surface.Plane.compactNet β hv (ht.mono_left hu)
local notation "locals" => Surface.Plane.localNet β hv (ht.mono_left hu)

variable {D E : Set ℂ}
    {A M : VonNeumannAlgebra (Surface.Plane.Hilbert β hv (ht.mono_left hu))}

include hS hR he in
set_option maxHeartbeats 1000000 in
theorem factor (hi : Expands r) (hD : Sweep.Window D) (ho : IsOpen E)
    (hDE : closure D ⊆ E) (hcyc : Dense {y | ∃ R ∈ A, y = R vac})
    (hc : compacts E ≤ A.commutant) (hm : Cover locals E M)
    {Q : Multiply.Rows.Sites} (hq : ∀ i, Q i ⊆ sites t alignedPose D i)
    {I : Type} [DecidableEq I] {L : Field 2 → I}
    (hL : ∀ j, MeasurableSet (L ⁻¹' {j})) (k : ℕ → ℕ)
    (b : ∀ i, Entry.Head (Q i) (sites t alignedPose D i) (k i) → I)
    (hs : Multiply.Rows.Strong (A := Q) (P := sites t alignedPose D) (k := k) ρ π g L b)
    {u : ℝ} (hr : 0 < u) (T : Multiply.Rows.Table (Multiply.Rows.low Q k)) (i j : I)
    (hf : ComplexScalar ρ μ π g V (fun p σ => Product.Rows.rimCoefficient β k b T i j u p
      (Entry.rim (Q p.1) (sites t alignedPose D p.1) (k p.1) σ))) :
    Reduces realize M ((Product.Rows.factorTable β hq k b hr T i j).read V) := by
  rw [Product.Rows.factor_read β hq k b T i j hr hv]
  exact (complex r hS hR hu hv ht he hi hD ho hDE hcyc hc hm k
    (Product.Rows.coefficientTable β hq k b T i j hr) (Product.Rows.coefficientWeight β hq k b T i j u)
    (fun _ => rfl) hf).mul
      (mask r hS hR hu hv ht he hi hD ho hDE hcyc hc hm hq hL k b hs i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Magnetic
end
