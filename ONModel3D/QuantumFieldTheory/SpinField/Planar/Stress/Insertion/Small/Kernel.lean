module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Small.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Local

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Filter MeasureTheory
open scoped Topology ContDiff

namespace Insertion.Small

open Wick WardFlux


/-! Uniform pointwise comparison on the support of a center mask.
The pure magnetic bound allows the coefficient to depend only on the
magnetic variables even as the stress approaches one of them. -/

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
  {G : ScalarStressKernel 2 (Fin 2)} {n : ℕ} {T : Insertion}

def EntryBound (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (n : ℕ) (C : ℝ) : Prop :=
  ∀ (i : Fin n) (l : Fin n → Fin 2) (y : Config 2 n), Function.Injective y →
    ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ x : Point 2, (∀ a, s ≤ radius (y a - x)) →
      ∀ a b : Fin 3, |entry G l y a b x| ≤ C * envelope Δ i y / s^3

theorem entry_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hc : G.IsConformal (fun _ => Δ)) (hs : HasPointSplitting G Δ B) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ EntryBound G Δ n C := by
  let A (p : Fin 3 × Fin 3) : Tensor := Splitting.symmetricPart (Matrix.single p.1 p.2 1)
  let q (p : Fin 3 × Fin 3) := Real.sqrt |Radial.profileLimit G Δ B (A p) (A p)|
  let C := ∑ p, q p
  have hq (p) : 0 ≤ q p := Real.sqrt_nonneg _
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => hq _
  have hm := magneticCount_pos Δ n
  refine ⟨8 * (C+1) * magneticCount Δ n, by positivity,
    fun i l y hy s hp hp' x hd a b => ?_⟩
  obtain ⟨u,hu⟩ := exists_nearest x y i.pos
  have hv := order_last i u
  have ht := order_penultimate i u
  have hr : 1 ≤ 2 / s := by rw [le_div_iff₀ hp]; linarith
  have hh (t : Fin n) : 2 ≤ 2 / s * radius (y t - x) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hp]
    exact mul_le_mul_of_nonneg_left (hd t) (by norm_num)
  have he := magnetic_bound hν hS h hG hc hs hr l hu (terminal_swap hv ht).1 hy hh
    (A := A (a,b)) (Splitting.symmetricPart_symm _)
  have hx := exterior_cons hy hh
  have ha : G (n+1) (Fin.cons (.inr (A (a,b))) (.inl ∘ l)) (Fin.cons x y) =
      entry G l y a b x := Splitting.head_symmetric hc.stress hx _ (Matrix.single a b 1)
  rw [ha, ← weight_swap hv ht] at he

  have h₁ : q (a,b) ≤ C+1 :=
    (Finset.single_le_sum (f := q) (fun p _ => hq p) (Finset.mem_univ (a,b))).trans
      (le_add_of_nonneg_right zero_le_one)
  have h₂ := weight_le_envelope Δ i u y
  refine he.trans ?_
  change q (a,b) * (2/s)^3 * (magneticCount Δ n * magneticWeight Δ (order i u) y) ≤ _
  calc
    _ ≤ (C+1) * (2/s)^3 * (magneticCount Δ n * envelope Δ i y) :=
      mul_le_mul (mul_le_mul_of_nonneg_right h₁ (by positivity))
        (mul_le_mul_of_nonneg_left h₂ hm.le)
        (mul_nonneg hm.le (magneticWeight_nonneg _ _ _)) (by positivity)
    _ = _ := by ring

def Velocity (v : Fin 3 → RealTest) (L : ℝ) : Prop :=
  ∀ b x, ‖fderiv ℝ (v b) x‖ ≤ L

theorem velocity_bound (v : Fin 3 → RealTest) : ∃ L : ℝ, 0 < L ∧ Velocity v L := by
  obtain ⟨A,hA⟩ := (Set.finite_range (fun b => SchwartzMap.seminorm ℝ 0 1 (v b))).bddAbove
  refine ⟨max 1 A, one_pos.trans_le (le_max_left _ _), fun b x => ?_⟩
  have hv := SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ (v b) 1 x
  rw [norm_iteratedFDeriv_one] at hv
  exact hv.trans ((hA (Set.mem_range_self b)).trans (le_max_right _ _))

variable {v : Fin 3 → RealTest} {C L s : ℝ} {y : Config 2 n}

theorem Velocity.diff (hv : Velocity v L) (b : Fin 3) (x p : Point 2) :
    |v b x - v b p| ≤ L * ‖x-p‖ := by
  rw [← Real.norm_eq_abs]
  exact (convex_univ : Convex ℝ (Set.univ : Set (Point 2))).norm_image_sub_le_of_norm_fderiv_le
    (fun _ _ => (v b).differentiableAt) (fun a _ => hv b a)
    (Set.mem_univ p) (Set.mem_univ x)

theorem Velocity.partial (hv : Velocity v L) (a b : Fin 3) (x : Point 2) :
    |fderiv ℝ (v b) x (Pi.single a 1)| ≤ L := by
  rw [← Real.norm_eq_abs]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  simpa [Pi.norm_single] using hv b x

theorem EntryBound.strain_le (hC : EntryBound G Δ n C) (hc : G.IsConformal (fun _ => Δ))
    (hv : Velocity v L) (hL : 0 ≤ L) (i : Fin n) (l : Fin n → Fin 2)
    (hy : Function.Injective y) (hs : 0 < s) (hs' : s ≤ 1)
    (x : Point 2) (hd : ∀ a, s ≤ radius (y a - x)) :
    |G (n+1) (Fin.cons (.inr (strain v x)) (.inl ∘ l)) (Fin.cons x y)| ≤
      9 * L * C * envelope Δ i y / s^3 := by
  have hx : Function.Injective (Fin.cons x y) := by
    refine Fin.cons_injective_iff.mpr ⟨?_,hy⟩
    rintro ⟨a,rfl⟩
    have he := hd a
    simp [radius] at he
    exact hs.not_ge he
  rw [gradient_expansion hc.stress l hx]
  have he := hC i l y hy s hs hs' x hd
  calc
    _ ≤ ∑ _a : Fin 3, ∑ _b : Fin 3, L * (C * envelope Δ i y / s^3) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      rw [abs_mul]
      exact mul_le_mul (hv.partial a b x) (he a b) (abs_nonneg _) hL
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat]
      ring

end Insertion.Small

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
