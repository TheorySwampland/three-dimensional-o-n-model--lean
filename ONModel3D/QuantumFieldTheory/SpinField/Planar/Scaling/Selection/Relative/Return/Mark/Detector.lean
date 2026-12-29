module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Metric.Matrix

/-! Use the actual detector to normalize the insertion. The
registered displacement is centered, so the Euler derivative
of its prescribed value is exactly the detector velocity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Mark

variable {ι : Type} [Fintype ι] [DecidableEq ι]

section Matrix

variable {B Y : Type} [CommRing B] [CommRing Y]

theorem conjugate (A : (Matrix ι ι B)ˣ) {K U P : Matrix ι ι B}
    (h : K*P = U*K) :
    (A.val*K)*P = Metric.feedback A U*(A.val*K) := by
  rw [mul_assoc,h,Metric.feedback,mul_assoc ((A : Matrix ι ι B)*U),
    ← mul_assoc (↑A⁻¹ : Matrix ι ι B),A.inv_mul,one_mul,mul_assoc]

theorem action (φ : B →+* Y) (A K : Matrix ι ι B) (v : ι → Y) :
    (φ.mapMatrix (A*K)).mulVec v =
      (φ.mapMatrix A).mulVec ((φ.mapMatrix K).mulVec v) := by
  rw [Matrix.mulVec_mulVec]
  exact congrArg (fun m => Matrix.mulVec m v) (φ.mapMatrix.map_mul A K)

theorem row (φ : B →+* Y) {u w : ι → B} {A : Matrix ι ι B}
    (h : ∀ i, u i = ∑ j, w j * A j i) (v : ι → Y) :
    ∑ i, φ (u i) * v i = ∑ j, φ (w j) * (φ.mapMatrix A).mulVec v j := by
  simp only [h,map_sum,map_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = φ (w j) * (∑ i, φ (A j i) * v i)
  simp only [Finset.mul_sum,mul_assoc]

end Matrix

variable {S T : Type} [CommRing S] [CommRing T] {A K : Matrix ι ι S}
    {R : Type*} (D : R → ι → R) (p : R → S) {B : R → ι → R} {x : ι → R}

theorem normalize (φ : S →+* T) (E : T → T) (w : ι → T)
    (hx : ∀ i, E (φ (p (x i))) = w i)
    (ha : ∀ i j, p (B (x i) j) = A i j)
    (hd : ∀ r i, p (B r i) = ∑ j, p (D r j) * A j i)
    (hB : ∀ r, E (φ (p r)) = ∑ i, φ (p (B r i)) * (φ.mapMatrix K).mulVec w i) :
    (φ.mapMatrix (A*K)).mulVec w = w ∧
    ∀ r, E (φ (p r)) = ∑ i, φ (p (D r i)) * w i := by
  let v := (φ.mapMatrix K).mulVec w
  have hv : (φ.mapMatrix A).mulVec v = w := by
    funext j
    have h := hB (x j)
    simp only [ha,hx] at h
    exact h.symm
  refine ⟨(action φ A K w).trans hv,fun r => (hB r).trans ?_⟩
  exact (row φ (u := p ∘ B r) (w := p ∘ D r) (A := A) (hd r) v).trans
    (congrArg (fun a : ι → T => ∑ i, φ (p (D r i)) * a i) hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Mark
end
