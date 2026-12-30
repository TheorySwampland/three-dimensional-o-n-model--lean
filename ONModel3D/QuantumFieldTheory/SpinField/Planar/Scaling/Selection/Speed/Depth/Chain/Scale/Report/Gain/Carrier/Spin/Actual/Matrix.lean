module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Coordinates

/-! Express the fixed kernel in the coordinates of the lattice recursion.
The matrices obtained from moving windows converge in operator norm
whenever their columns are the recorded coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Filter MeasureTheory Critical Stress NonGaussian
open Equator.Rigid (normalizedKernel normalizedLaw Measured)
open Selection.Network.Height.Window (readings inner outer synth)
open Selection.Network.Eliminate (low)
open Selection.Letter.Packet.Field Selection.Letter.Packet.Field.Plane.Vertex
open Selection.Letter.Packet.Field.Plane (chamber remote)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Stress.Shear.Positive (vacuum)
open ContinuousLinearMap (adjoint)
open Recursion (inBasis inBasis_apply tendsto_of_columns)
open Recursion.Hop (states wideRow coefficientMap)
open scoped Classical Topology RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ q : ℝ} {p : RealTest} {S : LatticeFamily}
    {m : ℕ} {R c : Spacing} {r : ℕ → ℕ → ℕ} {a : ℕ → ℕ} {I : Type} [Fintype I]
    [FiniteDimensional ℝ (low Q Δ q)]
    (h : WallSequence ν S p Q R m r a) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p)
    (s : Radial.System Q Δ) (hj : Joint Q) (ho : Interaction.OrthogonalLaw (normalizedLaw Q))
    (hm : 8 ≤ width m) (hR : R.val < 1/4096) (hc : c.val ≤ R.val) (hc₁ : c.val ≤ 1)
    (e : OrthonormalBasis I ℝ (low Q Δ q)) (F : I → readings (chamber 0 c))
    (Y : I → readings (remote 0 unit))

local notation "v" => vacuum (normalizedKernel Q) Δ
local notation "f₀" => wallMap s e hc F
local notation "g₀" => wideRow R (adjoint (synth e (outer s ∘ Y)))

def fixedMatrix : ℕ → (I → ℝ) →L[ℝ] I → ℝ :=
  inBasis e.toBasis.equivFunL (fun l => (coefficientMap f₀ g₀).comp (states s hj ho hm v f₀ g₀ l))

theorem fixedMatrix_single (j : I) (l : ℕ) :
    fixedMatrix s hj ho hm hc e F Y l (Pi.single j 1) =
      fun k => ⟪e k,coefficientMap f₀ g₀ (states s hj ho hm v f₀ g₀ l (e j))⟫ := by
  have he : e.toBasis.equivFunL.symm (Pi.single j 1) = e j := by
    exact _root_.Basis.equivFun_symm_single e.toBasis j
  rw [fixedMatrix,inBasis_apply,he]
  funext k
  change e.toBasis.equivFun _ k = _
  rw [Module.Basis.equivFun_apply,OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply]
  rfl

include h hp hw hQ hR in
theorem WallSequence.matrix
    (hclose : ‖(adjoint (synth e (outer s ∘ Y))).comp (synth e (inner s hc₁ ∘ F))-1‖ ≤ 1/4)
    (l : ℕ) {M : ℕ → (I → ℝ) →L[ℝ] I → ℝ}
    (hM : ∀ᶠ n in atTop, ∀ j : I, M n (Pi.single j 1) =
      kernelAt m (r n) (lowAt hν hS R e F ∘ r n) (coefAt hν hS R e F Y ∘ r n)
        (a n) (Pi.single j 1) l) :
    Tendsto M atTop (𝓝 (fixedMatrix s hj ho hm hc e F Y l)) := by
  refine tendsto_of_columns fun j => ?_
  rw [fixedMatrix_single]
  exact (h.kernel hν hS hp hw hQ s hj ho hm hR hc hc₁ e F Y hclose j l).congr'
    (hM.mono fun _ hn => (hn j).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
