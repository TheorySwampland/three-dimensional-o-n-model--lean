module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Word.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Algebra

/-! # Limits of ordered words including coincident disjoint marks -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Word

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram CenterPlane
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row Config)
open Recovery.Plane.Sheet.Mirror
open Recovery.Plane.Sheet.Mirror.Time (translate Bounded)
open NonGaussian (betaChi)
open scoped Topology ComplexInnerProductSpace


namespace Period

open Light.Plane (Whole step)
open Matrix
open Edge (digit)
open Recovery.Plane.Sheet.Mirror.Time (Span)
open scoped Matrix.Norms.L2Operator

local notation "Ω(" v ")" => UniqueCFT.Entropy.Planar.vacuum Recovery.Plane.face
  (ProbabilityMeasure.toMeasure v)

variable (P : Period) {ν : ProbabilityMeasure Config}
  (hν : IsFreeBoundaryState betaChi ν) (q : ℕ → ℕ+)
  (hq : Tendsto (fun i => (q i).val) atTop atTop)
  {s t u w : Finset Bit}

include hq in
/-- The partition used for the endpoint norm has no interior test steps. -/
theorem gram (A : Matrix (Row s) (Row s) ℂ) :
    Tendsto (fun v : ℕ × ℕ => Flat.close (q v.1) ((P.present v A)ᴴ * P.present v A)) limits
      (𝓝 ((‖digit hν s A (Ω(ν))‖ : ℂ)^2)) := by
  have h := P.close q hq hν (star A * A)
  rw [Edge.digit_mul,Edge.digit_star,ContinuousLinearMap.star_eq_adjoint,mul_apply_eq_comp,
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
    Tendsto (fun v => P.finish q D v
      (P.present v A * P.K v^(2*k) * P.present v X * P.K v^(2*l) * P.present v B))
      limits (𝓝 ⟪Ω(ν),(digit hν s A * step hν^k * digit hν u X *
        step hν^l * digit hν t B) (Ω(ν))⟫) := by
  simp only [MatrixAction.digit_eq_action]
  let z := ((Assembly.ordinary hν A).toSpan.comp (Assembly.ordinary hν X).toSpan hk).comp
    (Assembly.ordinary hν B).toSpan hl
  have he : z.value = fun σ => Assembly.kernel A σ *
      translate (2*k : ℕ) (Assembly.kernel X) σ *
      translate (2*k+2*l : ℕ) (Assembly.kernel B) σ := by
    simp only [z,Span.comp_value,Nat.zero_add,Nat.add_zero]
    rfl
  refine P.span q hq (D := D) z ?_ ?_
  · rw [he]
    exact ((regular_first hν A).mul (regular_kernel hν X _)).mul (regular_kernel hν B _)
  filter_upwards [P.fits s,P.fits u,P.fits t] with v ha hx hb
  let L := Flat.extend (q v.1) D
  have hL : 2*k+2*l+(q v.1).val = L.val := by
    change _ = (q v.1).val + D
    omega
  refine (Cycle.average_three v.2 (P.b v.1) (P.d v.1) L (P.present v A) (P.present v X)
    (P.present v B) (by omega : 0 < 2*k) (by omega : 0 < 2*l) (q v.1).pos hL).trans ?_
  apply congrArg (Torus.averageWith Angular.canonical betaChi (Cylinder.High.box L (P.b v.1) (P.d v.1)) v.2)
  funext η
  rw [P.mark ha,P.mark hx,P.mark hb,Nat.cast_zero,Recovery.Plane.Sheet.Mirror.Time.translate_zero,he]

include hq in
theorem four (A : Matrix (Row s) (Row s) ℂ) (X : Matrix (Row u) (Row u) ℂ)
    (Y : Matrix (Row w) (Row w) ℂ)
    (B : Matrix (Row t) (Row t) ℂ) {k j l D : ℕ} (hk : 0 < k) (hj : 0 < j) (hl : 0 < l)
    (hD : 2*k+2*j+2*l = D) :
    Tendsto (fun v => P.finish q D v
      (P.present v A * P.K v^(2*k) * P.present v X * P.K v^(2*j) *
       P.present v Y * P.K v^(2*l) * P.present v B))
      limits (𝓝 ⟪Ω(ν),(digit hν s A * step hν^k * digit hν u X *
        step hν^j * digit hν w Y * step hν^l * digit hν t B) (Ω(ν))⟫) := by
  simp only [MatrixAction.digit_eq_action]
  let z := (((Assembly.ordinary hν A).toSpan.comp (Assembly.ordinary hν X).toSpan hk).comp
    (Assembly.ordinary hν Y).toSpan hj).comp
    (Assembly.ordinary hν B).toSpan hl
  have he : z.value = fun σ => Assembly.kernel A σ *
      translate (2*k : ℕ) (Assembly.kernel X) σ *
      translate (2*k+2*j : ℕ) (Assembly.kernel Y) σ *
      translate (2*k+2*j+2*l : ℕ) (Assembly.kernel B) σ := by
    simp only [z,Span.comp_value,Nat.zero_add,Nat.add_zero]
    rfl
  refine P.span q hq (D := D) z ?_ ?_
  · rw [he]
    exact (((regular_first hν A).mul (regular_kernel hν X _)).mul
      (regular_kernel hν Y _)).mul (regular_kernel hν B _)
  filter_upwards [P.fits s,P.fits u,P.fits w,P.fits t] with v ha hx hy hb
  let L := Flat.extend (q v.1) D
  have hL : 2*k+2*j+2*l+(q v.1).val = L.val := by
    change _ = (q v.1).val + D
    omega
  refine (Cycle.average_four v.2 (P.b v.1) (P.d v.1) L (P.present v A) (P.present v X)
    (P.present v Y) (P.present v B) (by omega : 0 < 2*k) (by omega : 0 < 2*j)
     (by omega : 0 < 2*l) (q v.1).pos hL).trans ?_
  apply congrArg (Torus.averageWith Angular.canonical betaChi (Cylinder.High.box L (P.b v.1) (P.d v.1)) v.2)
  funext η
  rw [P.mark ha,P.mark hx,P.mark hy,P.mark hb,Nat.cast_zero,Recovery.Plane.Sheet.Mirror.Time.translate_zero,he]

include hq in
/-- Distinct interior marks have a positive heat separation. At zero
separation the two marks are read as a single matrix on their union. -/
theorem ordered (A : Matrix (Row s) (Row s) ℂ) (X : Matrix (Row u) (Row u) ℂ)
    (Y : Matrix (Row w) (Row w) ℂ) (B : Matrix (Row t) (Row t) ℂ)
    (hd : Disjoint u w) {k j l D : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hD : 2*k+2*j+2*l = D) :
    Tendsto (fun v => P.finish q D v
      (P.present v A * P.K v^(2*k) * P.present v X * P.K v^(2*j) *
        P.present v Y * P.K v^(2*l) * P.present v B))
      limits (𝓝 ⟪Ω(ν),(digit hν s A * step hν^k * digit hν u X *
        step hν^j * digit hν w Y * step hν^l * digit hν t B) (Ω(ν))⟫) := by
  by_cases hj : 0 < j
  · exact P.four hν q hq A X Y B hk hj hl hD
  have hj₀ : j = 0 := by omega
  subst j
  have h := P.three hν q hq A (MatrixAction.join hd X Y) B hk hl (D := D) (by omega)
  rw [Edge.digit_join] at h
  simp only [Nat.mul_zero,pow_zero,mul_one,mul_assoc] at h ⊢
  refine h.congr' ?_
  filter_upwards [P.present_join hd X Y] with v hv
  rw [hv]
  simp only [mul_assoc]

end Period

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Word
end
