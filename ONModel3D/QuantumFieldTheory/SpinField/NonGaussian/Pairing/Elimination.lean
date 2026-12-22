module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Form

/-! Passage from one projection to the joint law in os/gaussian.md.
At fixed order, expand the deficit along (X + Y) / √2. Its summands
are nonnegative, so equality in one direction forces equality word by word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing

open Critical MeasureTheory

variable {μ : FieldLaw 2} {n : ℕ}

/-- One fixed unit vector for every order and every Schwartz tuple. -/
def bisector : SpinSpace 2 :=
  (Real.sqrt 2)⁻¹ •
    (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ))

theorem norm_bisector : ‖bisector‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [bisector,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt (by norm_num),
    EuclideanSpace.norm_sq_eq]
  change (2 : ℝ)⁻¹ * (∑ i : Fin 2, ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) i‖^2) = 1^2
  norm_num [Fin.sum_univ_two,EuclideanSpace.single]

theorem bisector_test (f : RealTest) :
    directionalTest bisector f = (Real.sqrt 2)⁻¹ • ∑ a : Fin 2, componentTest (N := 2) a f := by
  rw [Fin.sum_univ_two]
  apply SchwartzMap.ext
  intro x
  change f x • bisector = (Real.sqrt 2)⁻¹ •
    (f x • (EuclideanSpace.single 0 (1 : ℝ) : SpinSpace 2) +
      f x • (EuclideanSpace.single 1 (1 : ℝ) : SpinSpace 2))
  rw [bisector,← smul_add,smul_comm]

theorem IntegrableWords.gap_projection (h : IntegrableWords μ) (hb : WordBound μ)
    {e : SpinSpace 2} (he : ‖e‖ = 1) (f : Fin n → RealTest) :
    h.gap n (fun i => directionalTest e (f i)) = h.gap n (fun i => componentTest 0 (f i)) := by
  rw [h.gap_apply,h.gap_apply,hb.projection he f]
  refine congrArg (· - mixedMoment μ (fun i => componentTest 0 (f i)))
    (pairSum_congr _ fun i _ j _ => ?_)
  simpa only [mixedMoment,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using
    hb.projection he ![f i,f j]

/-- Exact normalized expansion. For order 2m the prefactor is 2^(-m). -/
theorem IntegrableWords.gap_sum (h : IntegrableWords μ) (hb : WordBound μ)
    (f : Fin n → RealTest) :
    h.gap n (fun i => componentTest 0 (f i)) =
      (Real.sqrt 2)⁻¹ ^ n * ∑ l : Fin n → Fin 2,
        h.gap n (fun i => componentTest (l i) (f i)) := by
  rw [← h.gap_projection hb norm_bisector f]
  simp_rw [bisector_test]
  rw [(h.gap n).map_smul_univ (fun _ => (Real.sqrt 2)⁻¹),
    (h.gap n).map_sum (fun i (a : Fin 2) => componentTest a (f i))]
  simp only [RingHom.id_apply,Fin.prod_const,smul_eq_mul]

/-- Positivity of every deficit is the ingredient that permits termwise
elimination. Invariance of fixed projections by itself would not suffice. -/
theorem IntegrableWords.gap_word (h : IntegrableWords μ) (hb : WordBound μ)
    {f : Fin n → RealTest} (hf : ∀ i x, 0 ≤ f i x)
    (hz : h.gap n (fun i => componentTest 0 (f i)) = 0) (l : Fin n → Fin 2) :
    h.gap n (fun i => componentTest (l i) (f i)) = 0 := by
  rw [h.gap_sum hb f] at hz
  have he := (mul_eq_zero.mp hz).resolve_left (by positivity)
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => h.gap_nonneg hb c hf)).mp he l
    (Finset.mem_univ l)

/-- Polarize the first component on the positive cone. In the expansion of
the diagonal at the sum of the windows, the identity choice gives the
original tuple. All other choices, including repetitions, have the same sign. -/
theorem IntegrableWords.gap_axis (h : IntegrableWords μ) (hb : WordBound μ)
    (hd : ∀ f : RealTest, (∀ x, 0 ≤ f x) → h.gap n (fun _ => componentTest 0 f) = 0)
    {f : Fin n → RealTest} (hf : ∀ i x, 0 ≤ f i x) :
    h.gap n (fun i => componentTest 0 (f i)) = 0 := by
  have hp (x) : 0 ≤ (∑ i, f i) x := by
    rw [sum_apply]
    exact Finset.sum_nonneg fun i _ => hf i x
  have hsum : componentTest (0 : Fin (2 : ℕ+)) (∑ i, f i) =
      ∑ i, componentTest (0 : Fin (2 : ℕ+)) (f i) := by
    unfold componentTest
    rw [map_sum]
  have hz := hd _ hp
  rw [hsum,(h.gap n).map_sum (fun _ j => componentTest 0 (f j))] at hz
  have hpos (r : Fin n → Fin n) (_ : r ∈ Finset.univ) :
      0 ≤ h.gap n (fun i => componentTest 0 (f (r i))) :=
    h.gap_nonneg hb (fun _ => 0) (f := fun i => f (r i)) (fun i => hf _)
  exact (Finset.sum_eq_zero_iff_of_nonneg hpos).mp hz id (Finset.mem_univ id)

theorem IntegrableWords.wick_of_diagonal (h : IntegrableWords μ) (hb : WordBound μ)
    (hd : ∀ f : RealTest, (∀ x, 0 ≤ f x) → h.gap n (fun _ => componentTest 0 f) = 0)
    (l : Fin n → Fin 2) {f : Fin n → RealTest} (hf : ∀ i x, 0 ≤ f i x) :
    mixedMoment μ (fun i => componentTest (l i) (f i)) =
      wickMoment μ (fun i => componentTest (l i) (f i)) :=
  (sub_eq_zero.mp (h.gap_word hb hf (h.gap_axis hb hd hf) l)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing
end
