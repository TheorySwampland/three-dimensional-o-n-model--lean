module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Vertical.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder.Gradient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Rotation.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Conjugation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Mesh.Surface
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Order
import Mathlib.Tactic.Linarith

/-! For real states on both sides of a slit, the complex currents
are the actual real readings throughout both open slabs. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel

open QFTInfra.Foundation NonGaussian Critical MeasureTheory Filter
open Equator.Loop.Time.Light.Plane (origin Hilbert nested_le)
open Axis.Purity.Insert (Grid Column Location)
open Axis.Dilation (past physical_reverse_translate)
open Planar.Recovery.Plane (Realization)
open Planar.Recovery.Plane.Cone.Physical (translation)
open Thermal.Dose.Transport.Physical (inner_fixed)
open Selection.Network.Mobius (Table)
open Cylinder (point)
open scoped Topology InnerProductSpace ComplexConjugate

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {u : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν u t)
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {Y : Ξ → Field 2}
    (c : Realization ρ ν.toMeasure g.Q π Y
      (fun i => Planar.Recovery.Strong.Mesh.field g.F (probeUnit ν g.F g.p) (g.a i)))
    (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (d : Thermal.Dose.Transport.Physical.Mesh.Surface c hν g.raw g.vanishing g.limit hn
      g.large hW g.speed g.scale)
    (K : Column g) {Λ : Table →ₗ[ℝ] ℝ}
    {s b r a τ : ℝ}

local notation "Ω" => origin hν (nested_le u hW) g.tends
local notation "H" => Hilbert hν (nested_le u hW) g.tends
local notation "Θ" => Axis.Dilation.Reality.plane hν (nested_le u hW) g.tends
local notation "R" => travel (translation hν hW g.tends)

include d in
private theorem translated {x : H} (hx : (Θ).act x = x) (z : ℂ) :
    (Θ).act (R (0,z) x) = R (0,z) x := by
  rw [travel_apply,physical_reverse_translate hν g.raw g.vanishing g.limit hn g.large
    hW g.speed g.scale d.kinematics,hx]
  simp only [Radial.place,zero_smul,zero_add]
  rfl

include d in
theorem real (i j : Fin 3) (y : Location) {w x : H}
    (hw : (Θ).act w = w) (hx : (Θ).act x = x) (ha : 0 < a) (hb : 0 < b) :
    conj (Opening.element hW K i j y a b w x) =
      ((Opening.element hW K i j y a b w x).re : ℂ) := by
  have hi : (Opening.element hW K i j y a b w x).im = 0 := by
    apply inner_fixed (translated g c hn hW d hw _)
    rw [_root_.smul_apply,← Complex.coe_smul,map_smulₛₗ,Complex.conj_ofReal,
      Axis.Purity.Insert.Rotation.real hW K _ _ ha hb,translated g c hn hW d hx]
  rw [Complex.conj_eq_iff_im.mpr hi]
  exact Complex.ext rfl (by rw [hi,Complex.ofReal_im])

include d in
theorem coincide {A : H →L[ℂ] H} {x w : H}
    (h : Vertical.Session K hW s b r a Λ (A Ω) x Ω (A.adjoint w))
    (hA : (Θ).act (A Ω) = A Ω) (hx : (Θ).act x = x)
    (hw : (Θ).act (A.adjoint w) = A.adjoint w) (V : Point 2 → Point 2)
    (ht : 0 < τ) (ht' : τ ≤ s/40) (z : ℂ) (i : Fin 3) :
    below hW K V s b x A τ z i = (Cylinder.below (Vertical.tensor K Λ) V s τ z i : ℂ) ∧
    above hW K V s b w A τ z i = (Cylinder.above (Vertical.tensor K Λ) V s τ z i : ℂ) := by
  have hb : 0 < b := by linarith only [h.positive,h.ratio]
  have ha : 0 < s-τ-b := by linarith only [ht',h.ratio,h.positive]
  constructor
  · have he : (point (s-τ) z) 2 = s-τ := rfl
    unfold below Cylinder.below Cylinder.current
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h.early (y := point (s-τ) z) (by linarith) (by linarith),he,
      sub_sub_cancel,real g c hn hW d K i j _ hA hx ht ha,Complex.ofReal_mul,Complex.real_smul]
  have he : (point (s+τ) z) 2 = s+τ := rfl
  unfold above Cylinder.above Cylinder.current
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h.late (y := point (s+τ) z) (by linarith) (by linarith),he,add_sub_cancel_left,
    real g c hn hW d K i j _ (Axis.Dilation.Reality.plane_origin _ _ _) hw hb ht,
    Complex.ofReal_mul,Complex.real_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel
end
