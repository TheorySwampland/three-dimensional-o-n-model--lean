module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Single.Head

/-! All norm and remainder estimates are made on the genuine
magnetic extension. Only scalar external data are transferred to the
ordered family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

open MeasureTheory Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Filter Matrix Stress.Geometry Stress.Inversion ScalarStressKernel
open Splitting (symmetricPart symmetricPart_symm)

namespace Shear.Single

variable {K : Kernel 2} {Δ B : ℝ} {n : ℕ} {x : Point 2} {y : Config 2 n}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)}

open Conservation (frame frame_orthogonal)
open Fixed (contraction)

theorem magnetic_frames (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (m : ℕ) (l : Fin m → Fin 2 ⊕ Tensor) : Frames (magneticExtension K) l := by
  intro y hy
  have he := (hc.primary m l y hy).1 frame 0 1 frame_orthogonal one_pos
  simpa only [Function.comp_def, one_smul, add_zero, Real.one_rpow, one_mul] using he

theorem magnetic_shift (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (m : ℕ) (l : Fin m → Fin 2 ⊕ Tensor) : Translates (magneticExtension K) l := by
  intro y hy b
  have he := (hc.primary m l y hy).1 1 b 1 (by simp) one_pos
  have ht : transform 1 ∘ l = l := by
    funext j
    cases h : l j <;> simp [h,transform]
  rw [ht] at he
  simpa only [one_mulVec,one_smul,Real.one_rpow,one_mul] using he

theorem magnetic_inverts (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (m : ℕ) (l : Fin m → Fin 2 ⊕ Tensor) : Inverts (magneticExtension K) Δ l :=
  fun y hy => (hc.primary m l y hy).2

theorem magnetic_similar (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (m : ℕ) (l : Fin m → Fin 2 ⊕ Tensor) : Similar (magneticExtension K) Δ l :=
  fun y hy => (hc.primary m l y hy).1

theorem all_spin {l : Fin n → Fin 2 ⊕ Tensor} (hl : Inversion.count l = 0) :
    ∃ c : Fin n → Fin 2, l = .inl ∘ c := by
  rcases cases_label l with h | ⟨i,A,hi⟩
  · exact h
  have he : (l i).elim (fun _ => (0:ℕ)) (fun _ => 1) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hl i (Finset.mem_univ _)
  rw [hi] at he
  contradiction

theorem inversion_zero (hk : Conformal K Δ) (B : ℝ)
    (m : ℕ) (l : Fin m → Fin 2 ⊕ Tensor) (hl : Inversion.count l = 0) :
    Inverts (ordered K Δ B) Δ l := by
  obtain ⟨c,rfl⟩ := all_spin hl
  exact spin_law hk (fun n u y _ => congrFun (ordered_spin K Δ B n u) y) m c

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)

include hν hS h

theorem small_zero (B : ℝ) (m : ℕ) (l : Fin m → Fin 2 ⊕ Tensor)
    (y : Config 2 m) (hl : Inversion.count l = 0) :
    SmallOn (ordered K Δ B) Δ l y := by
  have hc := magneticExtension_conformal hν hS h
  have hw : Inversion.Wick K Δ := fun u _ hu => Fixed.Shell.four_wick hν hS h u hu
  have hs : SmallOn (magneticExtension K) Δ l y :=
    small_on_of_wick h.lower (fun n u x _ => congrFun (magneticExtension_spin K n u) x)
      (empty_kernel h.moments) h.normalization hw (pairing_symm_of_frames hc.permutation
        (magnetic_frames hc)) hc.positive (magnetic_shift hc)
      (fun _ _ _ => magnetic_inverts hc _ _) hl y
  obtain ⟨c,rfl⟩ := all_spin hl
  unfold SmallOn at hs ⊢
  rw [ordered_pair, ordered_spin]
  rwa [magneticExtension_spin] at hs

theorem angular_stencil (B : ℝ) (l : Fin n → Fin 2 ⊕ Tensor)
    (hx : Function.Injective (Fin.cons x y)) (u v : Direction) :
    Tendsto (fun t => signedRead (Inversion.pair (ordered K Δ B) Δ l y) x (stencil u v)
      (signedWeight u v) t / (2*t)^3) (𝓝[>] 0) (𝓝 0) := by
  have hc := magneticExtension_conformal hν hS h
  rw [ordered_pair]
  exact signed_limit (k := Inversion.count l)
    (fun m c z _ => congrFun (magneticExtension_spin K m c) z) hc hc.permutation hc.positive
    (magnetic_frames hc) (magnetic_shift hc)
    (fun _ _ _ => magnetic_inverts hc _ _) (fun _ _ _ => magnetic_similar hc _ _) rfl hx
    (stencil u v) (signedWeight u v) (highModes hν hS h _ _ (stencil_cancels u v))

end Shear.Single

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
