module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle.Compatible

/-! At a fixed order the global derivative commutes with the complete sum over interleavings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle

open Finset
open Acceleration.Start (Operation)
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {H L : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {D : Operation G} {E : Operation H} {R : Operation L}
    {A : ℕ → ℕ → G →ₗ[ℝ] H →ₗ[ℝ] L} {p q n k : ℕ}

def operator (D : Operation G) (k m : ℕ) : (ℕ → G) →ₗ[ℝ] G where
  toFun X := advance D k X m
  map_add' X Y := by
    simp only [advance,splitAt,Pi.add_apply,map_add,smul_add,sum_add_distrib]
    exact add_add_add_comm _ _ _ _
  map_smul' c X := by
    simp only [advance,splitAt,Pi.smul_apply,map_smul,RingHom.id_apply,
      smul_add,smul_sum]
    rw [smul_comm c]

theorem advance_weave (D : Operation G) (k : ℕ) (P : ℕ → ℕ → ℕ → G) (m : ℕ) :
    weave k (fun p q => advance D k (P p q) m) =
      advance D k (fun j => weave k (fun p q => P p q j)) m := by
  have he : (fun j => weave k (fun p q => P p q j)) = weave k P := by
    funext j
    simp only [weave,splitAt,Finset.sum_apply,Pi.smul_apply]
  rw [he]
  change weave k (fun p q => operator D k m (P p q)) = operator D k m (weave k P)
  simp only [weave,splitAt,map_sum,map_smul]

theorem weave_congr {F H : ℕ → ℕ → G} (he : ∀ i j, i+j = n → F i j = H i j) :
    weave n F = weave n H :=
  Shuffle.congr fun i j h => congrArg ((n.choose i:ℝ) • ·) (he i j h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle
end
