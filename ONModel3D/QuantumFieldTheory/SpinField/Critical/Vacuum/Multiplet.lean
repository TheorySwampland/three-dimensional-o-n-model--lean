module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.Reconstruction
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.Cluster

/-! Reconstruction and clustering for a common labelled Wightman multiplet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom

variable {d : ℕ} {Label : Type} {W : JointDistribution d Label}

theorem ProductPositive.commonVacuum (hp : ProductPositive W)
    (hn : ∀ (l : Fin 0 → Label) (f : Test d 0), W 0 l f = f 0) (hl : Locality W) :
    HasCommonVacuum W :=
  hasCommonVacuum hn hp.hermitian hp.joint hl

/-- The positive form and clustering need only be established on products.
The same label family supplies all fields of the final record. -/
theorem ProductPositive.multiplet (hp : ProductPositive W)
    (hn : ∀ (l : Fin 0 → Label) (f : Test d 0), W 0 l f = f 0)
    (hg : ∃ (w : ℕ) (A B : ℝ), 0 < w ∧ 0 < A ∧ 0 < B ∧
      ∀ n : ℕ, 0 < n → ∀ (l : Fin n → Label) (f : Test d n),
        ‖W n l f‖ ≤ A * B ^ (n ^ 2) * growthSeminorm (n * w) f)
    (ht : Translation W)
    (hr : ∀ (n : ℕ) (l : Fin n → Label) (L : Matrix (Fin (d+1)) (Fin (d+1)) ℝ),
      IsProperOrthochronous L → ∀ f g : Test d n,
        (∀ x, g x = f (fun i => (metricAdjoint L).mulVec (x i))) → W n l g = W n l f)
    (hl : Locality W) (hc : ProductCluster W) (hs : JointSpectralSupport W) :
    IsWightmanMultiplet W where
  normalized := hn
  hermitian := hp.hermitian
  growth := hg
  translation := ht
  lorentz := hr
  positive := hp.joint
  locality := hl
  cluster := hc.joint hp.joint ht
  spectral := hs
  vacuum := hp.commonVacuum hn hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end
