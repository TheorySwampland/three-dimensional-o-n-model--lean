module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Design
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Smooth.Result

/-! Simultaneous selection of a screened thermal design and its smooth tensor rule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

open Critical QFTInfra.Foundation

/-- Choose the same net for the transfer estimates and all marked words. -/
theorem screened (ht : Current.BoundedTwist) (S : LatticeFamily) (K : Set (FieldLaw 2)) :
    ∃ (d : Design) (H : ℝ), 0 ≤ H ∧ d.Settled S K H 0 1 ∧ d.Screened :=
  screened_of_shellAverage ht S K (Detect.Mesh.Root.Block.shellAverage ht)

/-- The uniform selection also supplies differentiability of each moving stress reading. -/
theorem smooth_design {S : LatticeFamily} {K : Set (FieldLaw 2)} {η c C : ℝ}
    (ht : Current.BoundedTwist) (hS : IsRawField S) (hg : Growth η c C)
    (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hK : K ⊆ family S) (hKi : ∀ Q ∈ K, ∀ t : ℝ, action t Q ∈ K) :
    ∃ (d : Design) (H : ℝ), 0 ≤ H ∧ d.Settled S K H 0 1 ∧ d.Screened ∧
    ∃ (D : ℝ) (f : Rule S K D), f.tensor = (fun Q _ => d.limitTensor S Q) ∧
      f.Common ∧ f.Visible ∧
      (∀ Q hQ {n : ℕ} (l : Fin n → Fin 2) (y : Config 2 n) (x : Point 2),
        Function.Injective (Fin.cons x y) → ∀ B : Stress.Tensor, B.transpose * B = 1 → ∀ i j,
          f.tensor Q hQ n l (B.mulVec ∘ y) i j (B.mulVec x) =
            ∑ a, ∑ b, B i a * B j b * f.tensor Q hQ n l y a b x) ∧
      (∀ Q hQ, Motion.Regular (f.tensor Q hQ)) ∧
      ∀ Q hQ {n : ℕ} (l : Fin n → Fin 2) (y : Config 2 n) (x : Point 2),
        Function.Injective (Fin.cons x y) → ∀ i j, ContDiffAt ℝ 1 (f.tensor Q hQ n l y i j) x := by
  obtain ⟨d,H,hH,hd,hs⟩ := screened ht S K
  obtain ⟨D,f,hf,hu,hv,ho,hl⟩ := d.construct_covariant hd hH one_pos hS hg hη hc hC hK hKi
  exact ⟨d,H,hH,hd,hs,D,f,hf,hu,hv,ho,fun Q hQ => (hl Q hQ).2.1,
    f.smooth hS hg hη hc hC hK hKi hu (fun Q hQ => (hl Q hQ).1)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design
end
