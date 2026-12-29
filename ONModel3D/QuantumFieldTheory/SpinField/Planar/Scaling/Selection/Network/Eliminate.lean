module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Sample.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Wall.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Template.Gram.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Dilation
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Equator.Law (dimension)
open Equator.Rigid (Measured)
open Sample (outer Response Exterior)
open scoped Topology Ring

/-- Measured in units of a sphere with physical radius one, the
integer cube has radius R. Its reference spacing at i>0 is R/i. -/
def sampleMesh (R : Spacing) (i : ℕ) : Spacing :=
  Dilation.mesh R (Construction.Response.mesh i)

theorem vanishing (R : Spacing) : Vanishing (sampleMesh R) := by
  have h : Tendsto (fun i => (Construction.Response.mesh i).val) atTop (𝓝 0) :=
    Construction.Response.mesh_vanishing
  change Tendsto (fun i => R.val * (Construction.Response.mesh i).val) atTop (𝓝 0)
  simpa only [mul_zero] using h.const_mul R.val

theorem sampleMesh_val (R : Spacing) {i : ℕ} (hi : 0 < i) :
    (sampleMesh R i).val = R.val / i := by
  change R.val * (Construction.Response.mesh i).val = _
  rw [Construction.Response.mesh_val hi,div_eq_mul_inv]

theorem radius_limit (R : Spacing) :
    Tendsto (fun i => (sampleMesh R i).val * (i:ℝ)) atTop (𝓝 R.val) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with i hi
  rw [sampleMesh_val R hi,div_mul_cancel₀ _ (Nat.cast_pos.mpr hi).ne']

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {C K : ℝ} {R : Spacing}

def Returns (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily) (p : RealTest)
    (Q : FieldLaw 2) (R : Spacing) (K C : ℝ) : Prop :=
  ∀ r : ℕ → ℕ, Tendsto r atTop atTop →
    Tendsto (fun n => law ν S (probeUnit ν S p) (sampleMesh R (r n))) atTop (𝓝 Q) →
      Response hν Q (dimension p Q) (sampleMesh R ∘ r) r K C

def Works {κ : Type} [Fintype κ] {Δ : ℝ} [FiniteDimensional ℝ (low Q Δ 21)]
    (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily) (p : RealTest)
    (e : OrthonormalBasis κ ℝ (low Q Δ 21)) (R : Spacing) (C : ℝ) : Prop :=
    ∃ (c : κ → Interior R.val →₀ ℝ) (A : ℝ), 0 ≤ A ∧
      (low Q Δ 21).orthogonalProjectionOnto.comp (realize e c Q Δ) = 1 ∧
      ∀ᶠ B : ℕ in atTop, ∃ d : κ → Exterior →₀ ℝ,
        let f := realize e c Q Δ
        let g := (realize e d Q Δ).adjoint
        ‖g.comp f - 1‖ ≤ 1/4 ∧ IsUnit (g.comp f) ∧ ‖(g.comp f)⁻¹ʳ‖ ≤ 2 ∧
        (∀ n : ℕ, ‖Renew.marked (step Q Δ (B:ℝ)⁻¹)
          (Renew.remainder f g (g.comp f)⁻¹ʳ) n‖ ≤ (((B:ℝ)⁻¹)^20)^n) ∧
        ∃ U ∈ 𝓝 Q, ∀ᶠ i in atTop, law ν S (probeUnit ν S p) (sampleMesh R i) ∈ U →
          Wall.Effective e ν A C B i (fun j => Sample.inner hν (sampleMesh R i) i (c j))
            (fun j => outer hν (sampleMesh R i) Δ (d j))

private theorem works {κ : Type} [Fintype κ] [FiniteDimensional ℝ (low Q (dimension p Q) 21)]
    (e : OrthonormalBasis κ ℝ (low Q (dimension p Q) 21))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p)
    (hR : R.val < 1) (hK : 0 < K) (hC : 0 ≤ C)
    (h : Returns hν S p Q R K C) :
    Works hν S p e R C := by
  let a := sampleMesh R
  have s := Letter.Packet.Field.Radial.of_measured hν hS hp hw hQ
  have hs := select e hν hS hp hQ s (vanishing R) (radius_limit R)
    R.property hR hK hC
  have hb : R.val/16 < R.val := by linarith only [show 0 < R.val from R.property]
  have hf (c : κ → Interior R.val →₀ ℝ) :=
    Sample.price hν hS hp hQ R.property hb c
  refine hs ?_ h
  intro c
  obtain ⟨A,hA,ha⟩ := hf c
  exact ⟨A,hA,fun r hr hl => ha (a := a ∘ r) (r := r) ((vanishing R).comp hr) hl
    ((radius_limit R).comp hr)⟩

/-- The only extra lattice-to-sphere input is simultaneous recovery of
finitely many exterior words and one moving mirror. All bounds use the
original lattice prediction and its actual exterior Gram. -/
theorem physical (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p)
    (hR : R.val < 1) (hK : 0 < K) (hC : 0 ≤ C)
    (h : Returns hν S p Q R K C) :
    let Δ := dimension p Q
    let W := low Q Δ 21
    letI : FiniteDimensional ℝ W :=
      (Letter.Packet.Field.Radial.of_measured hν hS hp hw hQ).finite 21
    let e := stdOrthonormalBasis ℝ W
    Works hν S p e R C := by
  let : FiniteDimensional ℝ (low Q (dimension p Q) 21) :=
    (Letter.Packet.Field.Radial.of_measured hν hS hp hw hQ).finite 21
  exact works (stdOrthonormalBasis ℝ (low Q (dimension p Q) 21)) hν hS hp hw hQ hR hK hC h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate
end
