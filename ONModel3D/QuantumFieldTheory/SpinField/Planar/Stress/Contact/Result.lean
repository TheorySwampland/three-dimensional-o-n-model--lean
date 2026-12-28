module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.BandLimit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Band
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

/-! Reduction of the full single-insertion lattice limit to the estimates
with a center exclusion. The magnetic diagonal band on the lattice is
controlled by the exterior comparison and the given field limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

open Critical.Interaction (Kernel)
open QFTInfra.Field.CorrelationFunction
open NonGaussian

variable {n : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {J : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ} {a : ℕ → Spacing}
    {D : Calibration} {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion} {W : Part → Width}
    {f : Fin n → SpinTest 2} {A : Point 2 → Tensor}

/-- The additional cutoff can be chosen after the lattice data alone. -/
theorem LatticeBand.exists_joint (hb : LatticeBand ν Δ B z D a W f A)
    (hc : LatticeTail ν Δ B z D a W f A (centerMask n))
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) :
    ∃ r : ℕ → ℕ, (∀ j, j ≤ r j) ∧ CutsCollision (fun j => jointMask n j (r j)) ∧
      LatticeTail ν Δ B z D a W f A (fun j => jointMask n j (r j)) := by
  choose r hr ht using fun j : ℕ =>
    ((eventually_ge_atTop j).and (hb j (1 / ((j : ℝ) + 1)) (by positivity))).exists
  exact ⟨r, hr, jointMask_cuts n r, hc.joint hf hA ht⟩

/-- No separate magnetic-band hypothesis is needed on the lattice.
The critical free state has positive finite spin moments. -/
theorem latticeBand_of_exterior (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M J K Δ)
    (hsep : Separated ν Δ B z D (correlations G) a)
    (hk : ∀ n (l : Fin n → Fin 2) (y : Config 2 n), Function.Injective y →
      G n (.inl ∘ l) y = K n l y)
    (ha : Vanishing a) (he : ContactGrid.ExteriorComparison ν Δ B z D a W n)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) :
    LatticeBand ν Δ B z D a W f A :=
  he.band (Threshold.reflected hν).2.2 hS h hsep hk ha hf hA

/-- Restore all contacts and all width schedules using one magnetic field,
one mixed kernel, and one insertion functional. -/
theorem contact_of_insertion (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M J K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (x : Config 2 m), Function.Injective x →
      G m (.inl ∘ l) x = K m l x)
    (hg : G.IsConformal (fun _ => Δ)) (hp : HasPointSplitting G Δ B)
    (hi : IsStressInsertion G Δ B T) (hD : Calibrated ν Δ B z D)
    (hsep : ∀ a, Vanishing a → Separated ν Δ B z D (correlations G) a)
    (hs : ∀ (n : ℕ) (f : Fin n → SpinTest 2), (∀ i, HasCompactSupport ⇑(f i)) →
      ∀ A, IsWindow A → SplitTail G Δ B f A (centerMask n))
    (he : ∀ a, Vanishing a → ∀ w, Fits D a w → BasicWidth w →
      ∀ n, ContactGrid.ExteriorComparison ν Δ B z D a (fun _ => w) n)
    (hl : ∀ a, Vanishing a → ∀ w, Fits D a w → BasicWidth w →
      ∀ (n : ℕ) (f : Fin n → SpinTest 2), (∀ i, HasCompactSupport ⇑(f i)) →
        ∀ A, IsWindow A → LatticeTail ν Δ B z D a (fun _ => w) f A (centerMask n))
    (ha : Vanishing a) : Contact ν S Δ B z D T a := by
  refine contact_of_basic hS hD ?_ ha
  intro b hb w hw hbasic n f hf A hA
  have hband := latticeBand_of_exterior hν hS h (hsep _ hb) hG hb
    (he b hb w hw hbasic n) hf hA
  have hpair := Insertion.splitBand hν hS h hG hg hp hf hA
  exact tendsto_smeared_of_band hS hb (hsep _ hb) (fun _ => hw) hg
    hi hp (hp.bound hg) hf hA (hs n f hf A hA) hpair
    (hl b hb w hw hbasic n f hf A hA) hband

theorem contact_of_center (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M J K Δ)
    (hc : IsConformalStressTensor μ K Δ B G T) (hD : Calibrated ν Δ B z D)
    (hsep : ∀ a, Vanishing a → Separated ν Δ B z D (correlations G) a)
    (hs : ∀ (n : ℕ) (f : Fin n → SpinTest 2), (∀ i, HasCompactSupport ⇑(f i)) →
      ∀ A, IsWindow A → SplitTail G Δ B f A (centerMask n))
    (he : ∀ a, Vanishing a → ∀ w, Fits D a w → BasicWidth w →
      ∀ n, ContactGrid.ExteriorComparison ν Δ B z D a (fun _ => w) n)
    (hl : ∀ a, Vanishing a → ∀ w, Fits D a w → BasicWidth w →
      ∀ (n : ℕ) (f : Fin n → SpinTest 2), (∀ i, HasCompactSupport ⇑(f i)) →
        ∀ A, IsWindow A → LatticeTail ν Δ B z D a (fun _ => w) f A (centerMask n))
    (ha : Vanishing a) : Contact ν S Δ B z D T a :=
  contact_of_insertion hν hS h hc.magnetization hc.conformal hc.splitting hc.insertion hD
    hsep hs he hl ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
