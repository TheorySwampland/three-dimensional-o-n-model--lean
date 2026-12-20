module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.Bound
public import NonzeroQFT.OSClusterProduct

/-! Translation-uniform estimates of mixed labelled two-block tests.
This is the joint version of the positive-form estimate in
OSReconstruction.Wightman.Reconstruction.WickRotation.SchwartzClusterClosure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open ConstructiveQFT.Model.Ising3D.ScalingLimit (clusterTensor)

variable {d n m : ℕ} {Label : Type*} {W : JointDistribution d Label}

def Translation (W : JointDistribution d Label) : Prop :=
  ∀ (n : ℕ) (l : Fin n → Label) (a : Point d) (f g : Test d n),
    (∀ x, g x = f (fun i => x i + a)) → W n l g = W n l f

theorem Translation.blockSize_eq (ht : Translation W) (l : Fin n → Label)
    (f : Test d n) (a : Point d) :
    blockSize W l (f.compSubConstCLM ℂ (fun _ => a)) = blockSize W l f := by
  unfold blockSize blockPair
  congr 2
  apply ht _ _ (-a)
  intro x
  simp only [SchwartzMap.conjTensorProduct_apply,SchwartzMap.compSubConstCLM_apply,
    splitFirst,sub_eq_add_neg]
  rfl

theorem clusterTensor_block (W : JointDistribution d Label) (l : Fin n → Label)
    (b : Fin m → Label) (f : Test d n) (g : Test d m) (a : Point d) :
    W (n+m) (Fin.append l b) (clusterTensor f g a) =
      blockPair W (l ∘ Fin.rev) b f.borchersConj (g.compSubConstCLM ℂ (fun _ => a)) := by
  have hl : (l ∘ Fin.rev) ∘ Fin.rev = l := by
    funext i
    simp
  rw [blockPair,hl,SchwartzMap.conjTensorProduct,SchwartzMap.borchersConj_borchersConj]
  exact congrArg _ (SchwartzMap.ext fun _ => rfl)

theorem clusterTensor_bound (hp : JointPositiveDefinite W) (ht : Translation W)
    (l : Fin n → Label) (b : Fin m → Label) (f : Test d n) (g : Test d m) (a : Point d) :
    ‖W (n+m) (Fin.append l b) (clusterTensor f g a)‖ ≤
      blockSize W (l ∘ Fin.rev) f.borchersConj * blockSize W b g := by
  rw [clusterTensor_block,← ht.blockSize_eq b g a]
  exact blockPair_bound hp _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end
