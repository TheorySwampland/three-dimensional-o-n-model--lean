module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Dilation

/-! The temperature-dependent change of magnetic unit preserves the
reflected Gram form after dilating the positions of each probe. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical Critical.Rotation QFTInfra.Foundation
open scoped InnerProductSpace

/-- A positive dilation acts on the positions and keeps their labels. -/
def Probe.dilate (r : ℝ) (hr : 0 < r) (p : Probe) : Probe where
  n := p.n
  label := p.label
  position := r • p.position
  positive := ⟨fun i => mul_pos hr (p.positive.1 i), fun _ _ h =>
    p.positive.2 (mul_left_cancel₀ hr.ne' h)⟩

theorem Probe.surjective_dilate (r : ℝ) (hr : 0 < r) :
    Function.Surjective (Probe.dilate r hr) := by
  rintro ⟨n,l,x,hx⟩
  refine ⟨(Probe.mk n l x hx).dilate r⁻¹ (inv_pos.mpr hr),?_⟩
  have he : r • r⁻¹ • x = x := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  simpa [Probe.dilate] using! he

/-- The magnetic factor is the measured inverse deviation to the probe's order. -/
def factor (Q : FieldLaw 2) (r : ℝ) (p : Probe) : ℝ :=
  (Real.sqrt (profile Q r))⁻¹ ^ p.n

theorem factor_pos {Q : FieldLaw 2} {r : ℝ} (hp : 0 < profile Q r) (p : Probe) :
    0 < factor Q r p := pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr hp)) _

private theorem mirror_dilate (r : ℝ) (hr : 0 < r) (p q : Probe) :
    mirrorPair 0 (p.dilate r hr).position (q.dilate r hr).position =
      r • mirrorPair 0 p.position q.position := by
  change mirrorPair 0 (r • p.position) (r • q.position) = _
  funext k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · simp [mirrorPair]
  · simp [mirrorPair]

variable {S : LatticeFamily} {Q : FieldLaw 2} {η c C : ℝ}

theorem Reflection.gram_dilate (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η)
    (hc : 0 < c) (hC : 0 < C) (hQ : Q ∈ family S) (r : ℝ) (hr : 0 < r)
    (B : Reflection Q) (B' : Reflection (action (Real.log r) Q)) (p q : Probe) :
    ⟪B'.vector p,B'.vector q⟫_ℂ =
      ⟪(factor Q r p : ℂ) • B.vector (p.dilate r hr),
        (factor Q r q : ℂ) • B.vector (q.dilate r hr)⟫_ℂ := by
  have hk := kernel_action hS hg hη hc hC hQ r hr (Fin.append p.label q.label)
    (mirrorPair 0 p.position q.position) (chart_injective (p.positive.pair q.positive))
  have hm := (B.gram (p.dilate r hr) (q.dilate r hr)).trans
    (congrArg (fun y : Config 2 (p.n+q.n) =>
      (Equator.Magnetic.kernel Q (p.n+q.n) (Fin.append p.label q.label) y : ℂ))
        (mirror_dilate r hr p q))
  calc
    _ = _ := B'.gram p q
    _ = _ := congrArg (fun a : ℝ => (a : ℂ)) hk
    _ = _ := by
      rw [inner_smul_left, inner_smul_right, hm, Complex.conj_ofReal,
        Complex.ofReal_mul, Complex.ofReal_pow, pow_add]
      simp only [factor, Complex.ofReal_pow, mul_assoc]
      rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
end
