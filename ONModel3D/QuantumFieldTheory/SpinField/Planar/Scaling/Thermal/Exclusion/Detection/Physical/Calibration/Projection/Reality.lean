module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Reference.Reduction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Lift.Reality

/-! The reset is real for layer conjugation. Its physical restriction
therefore induces an orthogonal projection on the real fiber. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Projection

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane (Hilbert nested nested_le realize)
open Equator.Plane.Bridge (Config)
open Equator.Rigid.Special.Axis.Dilation.Reality
open Selection.Threshold (Fiber)
open Positive.Cross (Frame)
open Positive.Cross.Plane (State)
open Positive.Disk.Cone (Realizes Member)
open Positive.Disk.Split (Mask Column actual norm_actual)
open Planar.Recovery.Plane.Arm.Product.Reset (reset reset_norm reset_self)
open scoped Topology InnerProductSpace ComplexConjugate

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    {hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop} {t : ℕ → ℝ} {ht : Tendsto t U atTop}

local notation "H" => Hilbert hν (nested_le U hW) ht
local notation "Θ" => plane hν (nested_le U hW) ht
local notation "J" => realize hν (nested_le U hW) ht
local notation "V" => nested U W

variable {P : Fiber} {F : Frame P (U : Filter ℕ)}
    {j : P.E → Hilbert hν (nested_le U hW) ht} {a : ℕ → Critical.Spacing}
    {X Z : Set ℂ} {v : ℕ → State} {x : P.E}

open Planar.Recovery.Plane
open Planar.Recovery.Plane.Arm.Law (bits bits_le Words)

theorem real_reset (a : ℕ → Critical.Spacing) (hd : Disjoint X Z) :
    push layer (reset a X Z hd) = reset a X Z hd := by
  refine Subtype.ext (funext fun p => ?_)
  let u := Hole.Assembly.single (Hole.Layer.law p) (bits_le a X p) (bits_le a Z p)
  let M := Hole.Project.entries (Patch.total p) (bits a X p) u
  change (coords _).push (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Words p) M) =
    Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Words p) M
  rw [push_matrix]
  refine congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Words p)) ?_
  ext x y
  simp only [Matrix.map_apply,M,Hole.Project.entries_apply]
  split <;> simp

theorem reset_fixed {hd : Disjoint X Z} {x y : H}
    (hx : (Θ).act x = x) (hy : Ultra.operator V (reset a X Z hd) (J x) = J y) :
    (Θ).act y = y := by
  have hx' : (limit layer V).act (J x) = J x :=
    show J ((Θ).act x) = J x from congrArg J hx
  apply (J).injective
  change (limit layer V).act (J y) = J y
  rw [← hy,limit_operator,real_reset,hx']

theorem reset_identity {hd : Disjoint X Z} {x y : H}
    (hy : Ultra.operator V (reset a X Z hd) (J x) = J y) :
    ⟪x,y⟫_ℂ = ⟪y,y⟫_ℂ := by
  let T := Ultra.operator V (reset a X Z hd)
  have hs : T.adjoint = T := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact reset_self _ _ _ _ _
  rw [← (J).inner_map_map x y,← (J).inner_map_map y y,← hy]
  change ⟪J x,T (J x)⟫_ℂ = ⟪T (J x),T (J x)⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right T,hs,← mul_apply_eq_comp,
    show T*T = T from Reference.reset_square _ _ _]

theorem applies (c : Coordinates (P := P) hν hW ht F j)
    (hj : Equator.Rigid.Special.Axis.Purity.Realizes (Θ) P j) (hd : Disjoint X Z)
    (hr : ∀ w, ∃ u, Ultra.operator V (reset a X Z hd) (J w) = J u) (hv : Realizes F v x) :
    ∃ y : P.E, Realizes F (fun i => reduction hν W (reset a X Z hd) i (v i)) y ∧
      ⟪x,y⟫_ℝ = ⟪y,y⟫_ℝ := by
  obtain ⟨u,hu⟩ := hr (j x)
  obtain ⟨y,rfl⟩ := hj.onto _ (reset_fixed (hW := hW) (hj.fixed x) hu)
  refine ⟨y,c.applies hu hv,Complex.ofReal_injective ?_⟩
  rw [← Lift.complex_inner hj,← Lift.complex_inner hj]
  exact reset_identity (hW := hW) hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Projection
end
