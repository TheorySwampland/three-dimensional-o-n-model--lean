module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Generation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Sufficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Build

/-! Joint zero-time data for a signed magnetic experiment in a
fixed physical frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs

open Selection.Threshold (Fiber)
open Positive.Cross (Frame)
open Cross.Plane (State)
open Split (Mask Operator actual Total)
open Disk.Cone (Tests Entries Reads Member Acts Realizes Separates)
open ContinuousLinearMap (adjoint)

variable {ι : Type*} {P : Fiber} [CompleteSpace P.E]

/-- The observations are independent of the choice of signed local
operator. The weak trial set is shared by the angular measurements,
the true Gibbs reference and the two signed legs. -/
structure Survey (u : Ultrafilter ι) (N : ι → ℕ) {a : ℝ} (ha : 0 < a)
    (F : Frame P (u : Filter ι)) (χ : P.Charge) (o : P.E) where
  nonzero : ∀ i, 0 < N i
  shell : ∀ i, Mask (size a (N i))
  probes : (ι → State) → P.E → Prop
  tests : Tests F probes
  vacuum : probes (fun _ => origin) o
  positive : Mixing.PositivePlane F
  order : Mixing.Order P χ
  exterior : Total F (fun i => size_pos ha (nonzero i))
  angles : Separating probes u o (fun i => size a (N i))
  reference : P.E
  separates : Separates P reference
  overlap : ⟪reference,o⟫_ℝ = ‖reference‖^2
  weak : Reads probes u (fun i => (column (shell i)).reference (size_pos ha (nonzero i))) reference

/-- The signed experiments use contractions on the Haar interior.
Only the vacuum norms have to be checked on both legs. -/
structure Scheme (u : Ultrafilter ι) (N : ι → ℕ) {a : ℝ} (ha : 0 < a)
    (F : Frame P (u : Filter ι)) (χ : P.Charge) (o : P.E) (X : P.E →L[ℝ] P.E)
    extends Survey u N ha F χ o where
  op : ∀ i, Operator (shell i)
  preserves : ∀ x ∈ P.positive, X x ∈ P.positive
  matrix : Entries probes u (fun i => actual (size_pos ha (nonzero i)) (op i)) X
  forward : Tendsto (fun i => ‖actual (size_pos ha (nonzero i)) (op i) origin‖)
    (u : Filter ι) (𝓝 ‖X o‖)
  back : Tendsto (fun i => ‖adjoint (actual (size_pos ha (nonzero i)) (op i)) origin‖)
    (u : Filter ι) (𝓝 ‖adjoint X o‖)

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
