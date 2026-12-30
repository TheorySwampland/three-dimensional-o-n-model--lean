module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Trial.Trace

/-! Limits of thermally ordered matrix words, including disjoint simultaneous insertions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Trial

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light.Slab
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Config Row)
open Planar.Recovery.Plane.Sheet.Mirror (Gate gate reflection)
open Planar.Recovery.Plane.Sheet.Mirror.Time (translate Bounded)
open Word (Regular Period limits)
open Surface.Plane (Whole unitVector step)
open Surface.Plane.Edge (digit)
open scoped Topology ComplexInnerProductSpace Matrix.Norms.L2Operator

open Matrix
open Surface.Plane.Speed.Mirror.Time (Span)

variable (β : Length.Band) (P : Period)

variable (q : ℕ → ℕ+) (hq : Tendsto (fun i => (q i).val) atTop atTop)
  {s t u w : Finset Bit}

include hq in
/-- The partition used for the endpoint norm has no interior test steps. -/
theorem gram (A : Matrix (Row s) (Row s) ℂ) :
    Tendsto (fun v : ℕ × ℕ => Strip.Flat.close β (q v.1) ((P.present v A)ᴴ * P.present v A)) limits
      (𝓝 ((‖digit β s A ((unitVector β))‖ : ℂ)^2)) := by
  have h := close β P q hq (star A * A)
  rw [Surface.Plane.Edge.digit_mul,Surface.Plane.Edge.digit_star,ContinuousLinearMap.star_eq_adjoint,mul_apply_eq_comp,
    ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K] at h
  refine h.congr' ?_
  filter_upwards [P.present_mul (star A) A,P.present_star A] with v hv hA
  rw [hv]
  change P.present v (star A) = _ at hA
  rw [hA]

include hq in
theorem three (A : Matrix (Row s) (Row s) ℂ) (X : Matrix (Row u) (Row u) ℂ)
    (B : Matrix (Row t) (Row t) ℂ) {k l D : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hD : 2*k+2*l = D) :
    Tendsto (fun v => finish β P q D v
      (P.present v A * K β P v^(2*k) * P.present v X * K β P v^(2*l) * P.present v B))
      limits (𝓝 ⟪(unitVector β),(digit β s A * step β^k * digit β u X *
        step β^l * digit β t B) ((unitVector β))⟫) := by
  let z := ((Surface.Plane.Speed.Mirror.Assembly.ordinary β A).toSpan.comp (Surface.Plane.Speed.Mirror.Assembly.ordinary β X).toSpan hk).comp
    (Surface.Plane.Speed.Mirror.Assembly.ordinary β B).toSpan hl
  have he : z.value = fun σ => Surface.Plane.Speed.Mirror.Assembly.kernel β A σ *
      translate (2*k : ℕ) (Surface.Plane.Speed.Mirror.Assembly.kernel β X) σ *
      translate (2*k+2*l : ℕ) (Surface.Plane.Speed.Mirror.Assembly.kernel β B) σ := by
    simp only [z,Span.comp_value,Nat.zero_add,Nat.add_zero]
    rfl
  refine span β P q hq (D := D) z ?_ ?_
  · rw [he]
    exact ((regular_first β A).mul (regular_kernel β X _)).mul (regular_kernel β B _)
  filter_upwards [P.fits s,P.fits u,P.fits t] with v ha hx hb
  let L := Equator.Loop.Time.Light.Slab.Flat.extend (q v.1) D
  have hL : 2*k+2*l+(q v.1).val = L.val := by
    change _ = (q v.1).val + D
    omega
  refine (Strip.Cycle.average_three β v.2 (P.b v.1) (P.d v.1) L (P.present v A) (P.present v X)
    (P.present v B) (by omega : 0 < 2*k) (by omega : 0 < 2*l) (q v.1).pos hL).trans ?_
  apply congrArg (Torus.averageWith Angular.canonical (β : ℝ) (Cylinder.High.box L (P.b v.1) (P.d v.1)) v.2)
  funext η
  rw [mark β P ha,mark β P hx,mark β P hb,Nat.cast_zero,Recovery.Plane.Sheet.Mirror.Time.translate_zero,he]

include hq in
theorem four (A : Matrix (Row s) (Row s) ℂ) (X : Matrix (Row u) (Row u) ℂ)
    (Y : Matrix (Row w) (Row w) ℂ)
    (B : Matrix (Row t) (Row t) ℂ) {k j l D : ℕ} (hk : 0 < k) (hj : 0 < j) (hl : 0 < l)
    (hD : 2*k+2*j+2*l = D) :
    Tendsto (fun v => finish β P q D v
      (P.present v A * K β P v^(2*k) * P.present v X * K β P v^(2*j) *
       P.present v Y * K β P v^(2*l) * P.present v B))
      limits (𝓝 ⟪(unitVector β),(digit β s A * step β^k * digit β u X *
        step β^j * digit β w Y * step β^l * digit β t B) ((unitVector β))⟫) := by
  let z := (((Surface.Plane.Speed.Mirror.Assembly.ordinary β A).toSpan.comp (Surface.Plane.Speed.Mirror.Assembly.ordinary β X).toSpan hk).comp
    (Surface.Plane.Speed.Mirror.Assembly.ordinary β Y).toSpan hj).comp
    (Surface.Plane.Speed.Mirror.Assembly.ordinary β B).toSpan hl
  have he : z.value = fun σ => Surface.Plane.Speed.Mirror.Assembly.kernel β A σ *
      translate (2*k : ℕ) (Surface.Plane.Speed.Mirror.Assembly.kernel β X) σ *
      translate (2*k+2*j : ℕ) (Surface.Plane.Speed.Mirror.Assembly.kernel β Y) σ *
      translate (2*k+2*j+2*l : ℕ) (Surface.Plane.Speed.Mirror.Assembly.kernel β B) σ := by
    simp only [z,Span.comp_value,Nat.zero_add,Nat.add_zero]
    rfl
  refine span β P q hq (D := D) z ?_ ?_
  · rw [he]
    exact (((regular_first β A).mul (regular_kernel β X _)).mul
      (regular_kernel β Y _)).mul (regular_kernel β B _)
  filter_upwards [P.fits s,P.fits u,P.fits w,P.fits t] with v ha hx hy hb
  let L := Equator.Loop.Time.Light.Slab.Flat.extend (q v.1) D
  have hL : 2*k+2*j+2*l+(q v.1).val = L.val := by
    change _ = (q v.1).val + D
    omega
  refine (Strip.Cycle.average_four β v.2 (P.b v.1) (P.d v.1) L (P.present v A) (P.present v X)
    (P.present v Y) (P.present v B) (by omega : 0 < 2*k) (by omega : 0 < 2*j)
     (by omega : 0 < 2*l) (q v.1).pos hL).trans ?_
  apply congrArg (Torus.averageWith Angular.canonical (β : ℝ) (Cylinder.High.box L (P.b v.1) (P.d v.1)) v.2)
  funext η
  rw [mark β P ha,mark β P hx,mark β P hy,mark β P hb,Nat.cast_zero,Recovery.Plane.Sheet.Mirror.Time.translate_zero,he]

include hq in
/-- Distinct interior marks have a positive heat separation. At zero
separation the two marks are read as a single matrix on their union. -/
theorem ordered (A : Matrix (Row s) (Row s) ℂ) (X : Matrix (Row u) (Row u) ℂ)
    (Y : Matrix (Row w) (Row w) ℂ) (B : Matrix (Row t) (Row t) ℂ)
    (hd : Disjoint u w) {k j l D : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hD : 2*k+2*j+2*l = D) :
    Tendsto (fun v => finish β P q D v
      (P.present v A * K β P v^(2*k) * P.present v X * K β P v^(2*j) *
        P.present v Y * K β P v^(2*l) * P.present v B))
      limits (𝓝 ⟪(unitVector β),(digit β s A * step β^k * digit β u X *
        step β^j * digit β w Y * step β^l * digit β t B) ((unitVector β))⟫) := by
  by_cases hj : 0 < j
  · exact four β P q hq A X Y B hk hj hl hD
  have hj₀ : j = 0 := by omega
  subst j
  have h := three β P q hq A (Planar.Recovery.Plane.Sheet.Mirror.MatrixAction.join hd X Y) B hk hl (D := D) (by omega)
  rw [Surface.Plane.Edge.digit_join] at h
  simp only [Nat.mul_zero,pow_zero,mul_one,mul_assoc] at h ⊢
  refine h.congr' ?_
  filter_upwards [P.present_join hd X Y] with v hv
  rw [hv]
  simp only [mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Trial
end
