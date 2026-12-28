module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Sparse.Descend
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Dilation of the separated entries in the measured physical unit.
No prescribed power, exponent or stationarity is needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Sparse

open Critical Critical.Interaction Filter QFTInfra.Foundation
open NonGaussian.Harmonic.Pair (axisPoint axis_ne)
open Stress (position)
open Length (Band)
open scoped Topology

variable {S : LatticeFamily} {P Q : FieldLaw 2} {n : ℕ} {r : ℝ}
    {a z : ℕ → Spacing} {b : ℕ → Band}

theorem scale (h : Realization S b a z P) (hS : IsRawField S) (hr : 0 < r)
    (hp : 0 < profile P r)
    (h' : Realization S b (zoomMesh r hr ∘ a) (fun i => zoomUnit (z i) hp) Q)
    (l : Fin (n+n) → Fin 2) {x : Config 2 (n+n)} (hx : Function.Injective x) :
    Equator.Magnetic.kernel P (n+n) l (r • x) =
      profile P r ^ n * Equator.Magnetic.kernel Q (n+n) l x := by
  let y (i : ℕ) := Collision.cell (zoomMesh r hr (a i)) ∘ x
  have ht : Tendsto (fun i => position (zoomMesh r hr (a i)) ∘ y i) atTop (𝓝 x) :=
    Equator.Magnetic.rounded_limit (zoomMesh_vanishing h.fine hr) tendsto_const_nhds
  have hu : Tendsto (fun i => position (a i) ∘ y i) atTop (𝓝 (r • x)) := by
    refine (ht.const_smul r).congr fun i => ?_
    funext j k
    simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,position,zoomMesh,Dilation.mesh]
    field_simp
  have hi : Function.Injective (r • x) :=
    fun _ _ he => hx (smul_right_injective _ hr.ne' he)
  have h₁ := h.moving hS l hi hu
  have h₂ := h'.moving hS l hx (x := y) ht
  refine tendsto_nhds_unique_of_eventuallyEq h₁ (h₂.const_mul (profile P r ^ n)) ?_
  refine Eventually.of_forall fun i => ?_
  have hz : (z i).val ^ (n+n) = profile P r ^ n * (zoomUnit (z i) hp).val ^ (n+n) := by
    rw [← two_mul,pow_mul,pow_mul,zoomUnit_sq,← mul_pow,mul_div_cancel₀ _ hp.ne']
  simp only [hz,mul_assoc]

theorem ray (hS : IsRawField S) (hP : P ∈ family S)
    (l : Fin n → Fin 2) {x : Config 2 n} (hx : Function.Injective x) :
    AnalyticOnNhd ℝ (fun t : ℝ => Equator.Magnetic.kernel P n l (t • x)) (Set.Ioi 0) := by
  obtain ⟨_,_,_,_,ha⟩ := reconstructs hS hP
  intro t ht
  have hi : Function.Injective (t • x) :=
    fun _ _ he => hx (smul_right_injective _ (ne_of_gt ht) he)
  have hv : AnalyticAt ℝ (fun r : ℝ => r • x) t := analyticAt_id.smul analyticAt_const
  exact (ha n l _ hi).comp (f := fun r : ℝ => r • x) hv

theorem profile_analytic (hS : IsRawField S) (hP : P ∈ family S) :
    AnalyticOnNhd ℝ (profile P) (Set.Ioi 0) := by
  have hy : Function.Injective (![axisPoint 1,0] : Config 2 2) :=
    Matrix.injective_pair_iff_ne.mpr (axis_ne one_pos)
  intro t ht
  refine ((analyticAt_const (v := (2:ℝ))).mul (ray hS hP ![0,0] hy t ht)).congr ?_
  filter_upwards [isOpen_Ioi.eventually_mem ht] with r hr
  have hxy : r • (![axisPoint 1,0] : Config 2 2) = ![axisPoint r,0] := by
    funext i j
    fin_cases i <;> simp [axisPoint,Pi.single_apply]
  simp only [Pi.mul_apply,Axis.component P hr,Equator.Rigid.line,hxy]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Sparse
