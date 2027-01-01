module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Pick
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Rectangle

/-! A far reply acts on the left of the same upper block and dual matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Letter.Period Letter.Period.Magnetic.Germ
open scoped Matrix Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {o : F.Tables} {r : ℕ} {u : Wide}
    {x : (Fin r → ℝ) → Table.Map F.Tone}
    (D : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ)
    (π : Reading (Separated.Quotient D M) J) (T : Fin r → J)
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem fixed_entry {I : Type} [MeasurableSpace I] [DiscreteMeasurableSpace I] [Fintype I]
    (c : I → ℝ) (i : I) :
    π (read o u x D M (F.fixedTable o c) i) = c i • (1 : J) :=
  (congrArg π (sample_const D M (c i))).trans (by rw [map_smul,map_one])

include hx h₀ in
set_option maxHeartbeats 1200000 in
theorem reply (A : F.Quantity o (κ × κ)) (hA : A.weight = Weight.one)
    (K : F.Quantity o ((κ ⊕ Fin 1) × (κ ⊕ Fin 1))) (hK : K.weight = Weight.one)
    (X : F.Quantity o (Fin F.ends.count × Fin r)) (hX : X.weight = Weight.one)
    (k : Fin F.ends.count) :
    result D M π T u x (F.reply A hA K hK X hX) k =
      ∑ i, F.ends.left i k •
        (((fun j => ∑ b, F.ends.right j b • result D M π T u x X b) ᵥ*
          matrixRead D M π u x A ᵥ* Block.top (Block.full D M π u x K)) i) := by
  change pick D M π T u x (F.reply A hA K hK X hX) (fun j => (k,id j)) = _
  erw [Frame.reply,pick_act D M π T hx h₀]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fixed_entry,smul_mul_assoc,one_mul]
  refine congrArg (F.ends.left i k • ·) ?_
  erw [pick_act D M π T hx h₀,Matrix.vecMul,dotProduct]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm]
  refine congrArg₂ (· * ·) ?_ rfl
  erw [pick_act D M π T hx h₀,Matrix.vecMul,dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]
  refine congrArg₂ (· * ·) ?_ rfl
  erw [pick_act D M π T hx h₀]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [fixed_entry,smul_mul_assoc,one_mul]
  rfl

omit [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem reply_pair (F : Frame κ) (c : Fin F.ends.count → J) (v : κ → J) :
    ∑ b, c b * ∑ i, F.ends.left i b • v i =
      v ⬝ᵥ (fun i => ∑ b, F.ends.left i b • c b) := by
  simp only [dotProduct,Finset.mul_sum,mul_smul_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
