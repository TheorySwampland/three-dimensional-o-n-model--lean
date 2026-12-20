module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.SourceVacuum

/-! Positivity of all mixed Wightman distributions. A single choice
of compact sources handles every entry of the finite Gram matrix,
including both vacuum faces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Reduced

open QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom QFTInfra.WightmanAxiom

variable {N : ℕ+} {M : MomentFamily N} {D : Reduced N} {n m : ℕ}

theorem OrderedRecovery.pairing (he : D.OrderedRecovery M) (hos : IsOSMultiplet M)
    (hh : Vacuum.Hermitian D.full) (l : Fin n → Fin N) (b : Fin m → Fin N)
    {φ : Test 2 n} {ψ : Test 2 m} {f : Source n} {g : Source m}
    (hφ : Matches φ f) (hψ : Matches ψ g) :
    Vacuum.blockPair D.full l b φ ψ = M (n+m) (Fin.append l b) (f.f.osConjTensorProduct g.f) := by
  cases m with
  | zero => exact he.source_empty hos hh l b hφ hψ
  | succ m => exact he.source_right hos l b hφ hψ

theorem OrderedRecovery.positive (he : D.OrderedRecovery M) (hos : IsOSMultiplet M)
    (h1 : ∀ l, M 1 l = 0) : JointPositiveDefinite D.full := by
  have hh := he.hermitian hos (he.one_zero hos h1)
  apply Vacuum.joint_of_dense (fun n => {φ : Test 2 n | ∃ f, Matches φ f}) matches_dense
  intro k n l φ hφ
  change ∀ i, ∃ f, Matches (φ i) f at hφ
  choose f hf using hφ
  have h := hos.positive k n l (fun i => (f i).f) (fun i => (f i).ordered)
    (fun i j => (f i).f.osConjTensorProduct (f j).f) (fun _ _ _ => rfl)
  simpa only [he.pairing hos hh (l _) (l _) (hf _) (hf _)] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Reduced
end
