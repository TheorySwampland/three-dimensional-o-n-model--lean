module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Instance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary.Result

/-!
# Agreement of the bond with the splitting kernel

If a neutral conserved vector of dimension two is zero, every limit of
the bond has the splitting kernel on all words with one bond and spins.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify

open Critical NonGaussian Scaling Filter MeasureTheory Recovery QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open Stress.Geometry
open Stress.Shear.Positive (Magnetic outside)
open Current.Lattice.Bound (IsLimit)
open Current.Lattice.Unique (Free Neutral VectorKernel)
open Current.Lattice.Replace (SingleAgrees)
open Current.SpinOne (spinOneValue hasSpinOne)
open scoped Topology RealInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ} {G : Mixed}
    {n : ℕ} {x : Point 2} {y : Config 2 n} {D : VectorKernel} {v : Fin 3 → Magnetic K Δ}

/-- Every neutral conserved vector of dimension two is zero. -/
def NeutralZero (K : Kernel 2) (Δ : ℝ) : Prop :=
  ∀ (D : VectorKernel) (v : Fin 3 → Magnetic K Δ), Neutral K Δ D v → v = 0

/-- A dilation moves separated points out of the unit ball. -/
theorem exists_outer (hy : Free (0 : Point 2) y) : ∃ t : ℝ, 0 < t ∧ t • y ∈ Outer n := by
  have h : ∀ᶠ t : ℝ in atTop, ∀ k, 1 < t * radius (y k) := eventually_all.mpr fun k =>
    (tendsto_id.atTop_mul_const (radius_pos (hy.2 k))).eventually_gt_atTop 1
  obtain ⟨t, ht, h₀⟩ := (h.and (eventually_gt_atTop 0)).exists
  refine ⟨t, h₀, (free_smul hy h₀).1, fun k => ?_⟩
  rw [Pi.smul_apply, radius_smul h₀.le]
  exact ht k

/-- A kernel with zero vectors vanishes at all separated points. -/
theorem kernel_zero (hD : Neutral K Δ D v) (hv : v = 0) (i : Fin 3) (l : Fin n → Fin 2)
    (hy : Free x y) : D i n l x y = 0 := by
  let u : Config 2 n := fun k => y k - x
  have hu : Free (0 : Point 2) u :=
    ⟨fun j k hjk => hy.1 (sub_left_injective hjk), fun k => sub_ne_zero.mpr (hy.2 k)⟩
  obtain ⟨t, ht, ho⟩ := exists_outer hu
  have h₁ := hD.represents i n l (t • u) ho.1 ho.2
  rw [hv, Pi.zero_apply, inner_zero_left] at h₁
  have h₂ := hD.scale i n l 0 u hu t ht
  rw [smul_zero, ← h₁] at h₂
  have h₃ : D i n l 0 u = 0 :=
    (mul_eq_zero.mp h₂.symm).resolve_left (Real.rpow_pos_of_pos ht _).ne'
  have h₄ := hD.translate i n l 0 u hu x
  have he : (fun k => u k + x) = y := funext fun k => sub_add_cancel _ _
  rw [zero_add, he, h₃] at h₄
  exact h₄

theorem agrees_of_neutral (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hc : CubeRecovery ν S z μ) (hG : ScalarCurrentKernel.IsConformal G (fun _ => Δ))
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (Current.spin ∘ l) x = K n l x) (hs : Multiple.HasSingleSplitting G Δ B) (hB : B ≠ 0)
    (h₁ : HasSpinOne (K 4) Δ B) (hz : NeutralZero K Δ) : SingleAgrees ν z G := by
  intro a ha H hH n i l x hx
  obtain ⟨v, hv⟩ := gap_neutral hν hS h ht hc ha hH hG hm hs hB h₁
  have hi := Fin.cons_injective_iff.mp ((Fin.cons_self_tail x).symm ▸ hx :
    Function.Injective (Fin.cons (x 0) (Fin.tail x) : Config 2 (n + 1)))
  have h₂ := kernel_zero hv (hz _ v hv) i l (x := x 0) (y := Fin.tail x)
    ⟨hi.2, fun k hk => hi.1 ⟨k, hk⟩⟩
  have h₃ := sub_eq_zero.mp h₂
  rwa [Fin.cons_self_tail] at h₃

/-- The agreement for the splitting kernel in the unit of the four-spin function. -/
theorem singleAgrees (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hc : CubeRecovery ν S z μ) (hz : NeutralZero K Δ) :
    SingleAgrees ν z (Multiple.kernel K Δ (spinOneValue (K 4) Δ)) :=
  agrees_of_neutral hν hS h ht hc (Primary.kernel_conformal hν hS h ht _)
    (fun n l x hx => Multiple.kernel_spin hν hS h ht _ n l x hx)
    (Multiple.kernel_uniform hν hS h ht _).single
    (Assembly.spinOneValue_pos hν hS h ht hc).ne' (hasSpinOne hν hS h) hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify
end
