module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Modes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Covariance
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Pointwise

/-! Simultaneous induction in the number of spectator stresses. Angular
fusion at order k uses only k-order inversion. The aperture comparison
then gives inversion at order k+1. Every additional asymptotic assumption
is on a pure four-point magnetic kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

namespace Inversion

open Filter Matrix Geometry ScalarStressKernel

open Geometry.Color (kernel kernel_traceless)
open Conservation (Permutes Smooth)
open NonGaussian Scaling MeasureTheory QFTInfra.Field.CorrelationFunction

variable {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {μ : FieldLaw 2} {S : LatticeFamily}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

/-- Angular fusion in any mixed word from angular cancellation in one
magnetic four-point function. -/
theorem angular_of_modes
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (hc : Regular G) (he : Permutes G) (hr : G.IsReflectionPositive) (hg : IsPolarized G)
    (hs : HasPointSplitting G Δ B) (hd : charge Δ B ≠ 0) (ha : HighModes K) :
    Angular G Δ := by
  have hf := all_frames h.primary hm he hg hs
  have ht := all_translations h.primary hm he hg hs
  have hsym := pairing_symm_of_frames he hf
  have hmag := magneticExtension_conformal hν hS h
  have hw : Wick K Δ := fun l _ hx => Fixed.Shell.four_wick hν hS h l hx
  have aux (k : ℕ) :
      (∀ n (l : Fin n → Fin 2 ⊕ Tensor) (y : Config 2 n), count l < k → AngularOn G Δ l y) ∧
      (∀ n (l : Fin n → Fin 2 ⊕ Tensor), count l = k → Inverts G Δ l) := by
    induction k with
    | zero =>
      refine ⟨fun _ _ _ hl => (Nat.not_lt_zero _ hl).elim, ?_⟩
      intro n l hl
      obtain ⟨c, rfl⟩ := zero_spin hl
      exact spin_law h.primary hm n c
    | succ k ih =>
      obtain ⟨ha₀, hi⟩ := ih
      have hsim := similar_up_to (k := k) h.primary hm he hg hs ha₀
      have ha₁ (n : ℕ) (l : Fin n → Fin 2 ⊕ Tensor) (y : Config 2 n) (hl : count l = k) :
          AngularOn G Δ l y :=
        fun _ hx => angularAt_of_modes ha hm hmag he hr hf ht hi (fun _ _ e => hsim _ _ e.le)
          hl hx hg hs hd
      have ha₂ (n : ℕ) (l : Fin n → Fin 2 ⊕ Tensor) (y : Config 2 n) (hl : count l < k + 1) :
          AngularOn G Δ l y := by
        rcases (Nat.le_of_lt_succ hl).eq_or_lt with e | e
        · exact ha₁ n l y e
        · exact ha₀ n l y e
      have hsim' := similar_up_to (k := k + 1) h.primary hm he hg hs ha₂
      have hz (n : ℕ) (l : Fin n → Fin 2 ⊕ Tensor) (y : Config 2 n) (hl : count l = k) :
          SmallOn G Δ l y :=
        small_on_of_wick h.lower hm (empty_kernel h.moments) h.normalization hw hsym hr ht hi hl y
      have hi' (c : ℕ → Fin 2) : StressTensor.Primary.Inverts Δ (kernel hg c) (k + 1) :=
        StressTensor.Primary.inverts_of_axial (kernel_traceless hg c)
          (kernel_similar_local hg (fun _ _ e => hsim' _ _ e.le) c)
          (kernel_axial_local hg hc hs ha₁ hz hi c)
      exact ⟨ha₂, fun _ l => inverts_succ hg he hi' l⟩
  exact fun n l y => (aux (count l + 1)).1 n l y (Nat.lt_succ_self _)

/-- The only collision input in addition to the frozen point-splitting
law concerns two magnetic diameters and no stress label. -/
theorem isConformal_of_modes
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (hc : Smooth G) (he : Permutes G) (hr : G.IsReflectionPositive) (hg : IsPolarized G)
    (hs : HasPointSplitting G Δ B) (hd : charge Δ B ≠ 0) (ha : HighModes K) :
    G.IsConformal (fun _ => Δ) :=
  isConformal_of_angular hν hS h hm hc he hr hg hs
    (angular_of_modes hν hS h hm (fun n l => (hc n l).continuousOn) he hr hg hs hd ha)

end Inversion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
