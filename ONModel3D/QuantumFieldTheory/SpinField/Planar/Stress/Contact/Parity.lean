module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Layer
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit

/-! The signed layer estimate at a fixed tensor parity. Neither the
physical scale of the layer nor the selected width enters its constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

open Critical.Interaction (Kernel)
open QFTInfra.Field.CorrelationFunction
open NonGaussian

namespace ContactGrid

variable {n : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {J : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ} {a : ℕ → Spacing}
    {D : Calibration} {W : Part → Width} {b : Spacing}

open WallGate (Cost)

variable {ε F H d ζ σ ξ : ℝ} {T : Tensor} {f : Fin n → SpinTest 2} {A : Point 2 → Tensor}

def ParityEstimate (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (D : Calibration) (a : ℕ → Spacing)
    (f : Fin n → SpinTest 2) (A : Point 2 → Tensor) (T : Tensor)
    (t : Fin 3 × Fin 3) (ξ : ℝ) : Prop :=
  ∀ᶠ R : ℝ in atTop, ∀ᶠ L : ℝ in atTop, ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop,
    ∀ Z Y, Supports (a k) R f A Z Y → ∀ j bottom w,
      AtLayer (stopRadius L (a k) D k (fun _ => w)) j bottom →
        ∀ (l : Fin n → Fin 2) (i : Fin n),
          |legPairing ν (readTensor Δ B z D (a k) k T (fun _ => w)) z (a k)
            f l j bottom i Z (centerWeight (a k) A t) Y| ≤ C * shellSize j ^ ξ

theorem parity_estimate
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M J K Δ)
    (hD : Calibrated ν Δ B z D) (hε : 0 < ε)
    (hf : ∀ c, FiniteComparison ν Δ c ε F) (hs : ∀ c, TemplateStart ν Δ B z c ε H)
    (hc : ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop,
      Cost betaChi (box (4*r)) (box r) (cubeWall (4*r)) C)
    (he : ∃ H : ℝ, 0 < H ∧ ∀ᶠ r : ℕ in atTop, ∀ m : ℕ, 8*r ≤ m →
      Cost betaChi (box m \ box (4*r)) (box m \ box (8*r)) (cubeWall (4*r+1)) H)
    (ha : Vanishing a) (hd : Δ < d) (hd' : d < 1) (hζ : 0 < ζ)
    (htr : Truncation σ) (hσ : 0 < σ) (hs' : σ < 1)
    {f : Fin (n+1) → SpinTest 2} (hA : IsWindow A) (hT : T.IsSymm)
    (ho : ∀ b k w, StressParity (readTensor Δ B z D b k T (fun _ => w)))
    (t : Fin 3 × Fin 3) :
    ParityEstimate ν Δ B z D a f A T t (σ - d - ζ) := by
  obtain ⟨U, hu⟩ := exists_testBound f
  obtain ⟨P, hP, hq⟩ := center_bound ha hA t
  obtain ⟨t₀, _, ht⟩ := packet_restore hν hS h hc he htr hσ hs' n hd hd'
  have hw := SmallWindow.readTensor_window_prediction_layer
    hν hS h hD hε hf hs hc he ha hd hd' hζ hT
  filter_upwards [eventually_ge_atTop (8 * ((t₀ : ℝ) + 5))] with R hR
  have hR' : 8 ≤ R := by linarith only [hR, Nat.cast_nonneg (α := ℝ) t₀]
  obtain ⟨G, hG, hg⟩ := ht R hR' U (P*U) hu.pos (mul_pos hP hu.pos)
  have hc' := layer_estimate hν hS h hD hε hf hs hc he ha hT hζ (n+1) hd hd'
    (show 0 < R by linarith only [hR'])
  filter_upwards [hc', hw, eventually_ge_atTop 1] with L hL hW hL'
  obtain ⟨C, hC, hc⟩ := hL
  obtain ⟨J₀, hJ, hj⟩ := hW
  refine ⟨pairingCost (n+1) t₀ C P U G J₀ σ,
    pairingCost_pos _ _ hC hP hu.pos hG hJ σ, ?_⟩
  filter_upwards [hc, hj, (Ratio.tendsto_atBot_of_vanishing ha).eventually hg]
    with k hk hpred hrestore Z Y hy j bottom w hstep l i
  have hp := hpred j bottom w hstep (firstCube t₀ (a k) j) (l i)
    (box (nearRadius (a k) j)) (Finset.Subset.refl _) (radialWeight (a k) j bottom)
    (fun y _ => radialWeight_bound _ _ _ y) (by
      rintro rfl y _ hn
      exact radialWeight_clear hn) (firstCube_window t₀ (a k) j)
  exact legPairing_bound (hk j bottom w hstep) hrestore hC hG hJ hσ hs' hd' hR
    (layer_mesh_le hL' hstep.1) hu hy (hq k Z) (readTensor_bounded _ _ _ _ _ _ _ _)
    (ho (a k) k w) (dependsOn_box_mono (firstCube_tensor t₀ hL' hstep.1)
      (readTensor_dependsOn _ _ _ _ _ _ _ _)) hp

variable {ι : Type} [Fintype ι]

theorem packetMoment_sum (ν : ProbabilityMeasure (SpinConfiguration 2))
    (X : ι → Observable) (hX : ∀ i, IsBoundedObservable (X i))
    (z : Spacing → Spacing) (b : Spacing) (l : Fin n → Fin 2) (x : Site)
    (Y : Fin n → Finset Site) (g : Fin n → Site → ℝ) :
    packetMoment ν (∑ i, X i) z b l x Y g = ∑ i, packetMoment ν (X i) z b l x Y g := by
  have hi (i : ι) := (((hX i).translate x).mul (packet_bounded z b l Y g)).integrable ν
  simp only [packetMoment, Finset.sum_apply, Finset.sum_mul]
  exact integral_finsetSum _ (fun i _ => hi i)

theorem legPairing_sum (ν : ProbabilityMeasure (SpinConfiguration 2))
    (X : ι → Observable) (hX : ∀ i, IsBoundedObservable (X i)) (z : Spacing → Spacing)
    (b : Spacing) (f : Fin n → SpinTest 2) (l : Fin n → Fin 2)
    (j : ℕ) (bottom : Bool) (i : Fin n) (Z : Finset Site) (q : Site → ℝ) (Y : Finset Site) :
    legPairing ν (∑ p, X p) z b f l j bottom i Z q Y =
      ∑ p, legPairing ν (X p) z b f l j bottom i Z q Y := by
  simp only [legPairing, centerAverage, packetMoment_sum ν X hX, Finset.mul_sum]
  exact Finset.sum_comm

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
