module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Boundary.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Scale.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Lift.Complex
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Lift.Exterior
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Scale.Placement

/-! The distant disk has a cyclic vacuum. Real parts of simultaneous
local lifts on that disk therefore approximate arbitrary real
vectors, with physical adjoint action on a second vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Boundary

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane (Hilbert nested nested_le realize localNet)
open Equator.Plane.Bridge (Config)
open Equator.Rigid.Special.Axis.Purity (Realizes)
open Equator.Rigid.Special.Axis.Purity.Insert (portion portion_fit portion_localized)
open Equator.Rigid.Special.Axis.Dilation.Reality
open Selection.Threshold (Fiber)
open Detection.Positive.Cross (Frame)
open Detection.Positive.Cross.Plane (State embed)
open Detection.Positive.Disk (origin)
open Detection.Positive.Disk.Cone (Member)
open Calibration
open scoped InnerProductSpace Topology

section

open TopologicalSpace (SeparableSpace)
open Ultra Recover
attribute [-instance] WithCStarModule.instCStarModuleComplex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Nontrivial E] [SeparableSpace E] {U : Ultrafilter ℕ}
    {V : Ultrafilter Index} {P : Patch} {J : E →ₗᵢ[ℂ] Space V Wave.Layer}
    {M : VonNeumannAlgebra E} {A : E →L[ℂ] E}

theorem both (hV : (V : Filter Index) ≤ mesh U)
    (hP : ∀ᶠ p in V, P.bits p ⊆ Patch.total p) (hl : Localized V J P M)
    (hA : A ∈ M) :
    ∃ X : operators Wave.Layer, Wave.On V P X ∧
      (∀ x, operator V X (J x) = J (A x)) ∧
      ∀ x, operator V (dagger X) (J x) = J (star A x) := by
  let r : ℝ := ‖A‖ + 1
  have hr : 0 < r := by unfold r; positivity
  have hn := Complex.ofReal_ne_zero.mpr hr.ne'
  have ha : ‖(r:ℂ)⁻¹ • A‖ ≤ 1 := by
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hr.le,inv_mul_le_iff₀ hr,mul_one]
    exact le_add_of_nonneg_right zero_le_one
  obtain ⟨X,hx,_,hf,hb⟩ := Lift.contractive hV hP hl (M.toStarSubalgebra.smul_mem hA _) ha
  have h (Z : operators Wave.Layer) : operator V (dagger Z) = star (operator V Z) :=
    operator_adjoint V (.of_forall fun _ => rfl)
  refine ⟨(r:ℂ) • X,Lift.on_smul hx _,fun x => ?_,fun x => ?_⟩
  · rw [Lift.operator_smul,_root_.smul_apply,hf,_root_.smul_apply,map_smul,
      smul_inv_smul₀ hn]
  rw [h,Lift.operator_smul,star_smul,← h,_root_.smul_apply,hb,star_smul,
    _root_.smul_apply,map_smul,star_inv₀,smul_inv_smul₀ (star_ne_zero.mpr hn)]

end

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    {hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop} {t : ℕ → ℝ} {ht : Tendsto t U atTop}

local notation "H" => Hilbert hν (nested_le U hW) ht
local notation "Θ" => plane hν (nested_le U hW) ht
local notation "J" => realize hν (nested_le U hW) ht
local notation "V" => nested U W
local notation "N" => localNet hν (nested_le U hW) ht
local notation "Ω" => Plane.origin hν (nested_le U hW) ht

variable {P : Fiber} {F : Frame P (U : Filter ℕ)}
    {j : P.E → Hilbert hν (nested_le U hW) ht}
    [TopologicalSpace.SeparableSpace (Hilbert hν (nested_le U hW) ht)]

open Thermal.Exclusion.Detection.Positive (size)
open UniqueCFT.Entropy.PulseWord.Algebra (Cyclic)
open Metric
open Calibration.Scale (distant)
open Edge (rowOn_of_window)

theorem reaches {n : ℕ → ℕ} {a : ℝ}
    (hn : Tendsto (fun i => (n i : ℝ) / Real.exp (t i)) U (𝓝 1))
    (ha : 0 < a) (hd : ∀ i, 1 ≤ size a (n i))
    (c : Coordinates (P := P) hν hW ht F j) (hj : Realizes (Θ) P j)
    {o : P.E} (ho : j o = Ω)
    (hc : Cyclic (N (ball (distant a) a)) Ω) : Reaches F hd := by
  have : Nontrivial H := physical_nontrivial hν hW ht
  intro x y ε he
  obtain ⟨_,⟨B,rfl⟩,hb⟩ := Metric.mem_closure_iff.mp (hc (j x)) ε he
  let D := ball (distant a) a
  obtain ⟨X,hX,h,h'⟩ := both (nested_le U hW) (.of_forall (portion_fit t D))
    (portion_localized hν hW ht isOpen_ball) B.property
  let w := B.val Ω
  obtain ⟨z,hz⟩ := hj.onto _ (coordinates_real (hW := hW) w)
  have hw : Ultra.operator V X (J (j o)) = J w := by rw [ho,h]
  have hx := c.reduces hw hz (c.vacuum ho)
  let u := fun i => row hν ((Equator.Rigid.Special.Axis.Purity.chosen ht
    (Plane.toWhole hν hW ht (j y))).val i)
  have hu (i) : F.lift i y = embed (u i) := c.lift i y
  refine ⟨reduction hν W X,u,?_,?_⟩
  · have hsub : j (z-x) = j z - j x := by
      rw [eq_sub_iff_add_eq,← hj.add,sub_add_cancel]
    have hf : ‖z-x‖ < ε := by
      rw [← hj.norm,hsub,hz,norm_sub_rev]
      exact (real_slice (Θ) (hj.fixed x) w).trans_lt (by rwa [dist_eq_norm] at hb)
    have hv := Tendsto.add hx (F.norm (z-x))
    rw [zero_add] at hv
    have hg := rowOn_of_window hW (isCompact_closedBall (distant a) a)
      (.of_forall (portion_support t _ _)) hX
    filter_upwards [hg,Scale.far ht hn ha,hv.eventually_le_const hf] with i hi hi' h₁
    refine ⟨Angle.remote hν (hd i) hW hi hi',?_,hu i⟩
    rw [map_sub,← dist_eq_norm] at h₁
    exact (dist_triangle _ _ _).trans h₁
  simp only [reduction_adjoint]
  exact c.carries hj.onto (fun a => ⟨_,h' a⟩) _ ⟨y,by
    simp only [Positive.Disk.Cone.Realizes,hu,dist_self]
    exact tendsto_const_nhds⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Boundary
end
