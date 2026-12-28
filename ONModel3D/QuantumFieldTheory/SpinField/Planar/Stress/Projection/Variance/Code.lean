module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Variance.Grid
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Moving a finite set into one rectangular array

A finite subset of a translate of a rank-three integer span admits
nonnegative bounded coordinates after changing the origin. The weight
array is filled with zero away from the chosen coordinates.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Spatial

open MeasureTheory ProbabilityTheory Finset
open QFTInfra.LatticeMaximalCorrelation

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)} [IsFiniteMeasure μ]
    {F G : Configuration S → ℝ} {N p : ℕ} {n : Normal}

variable {v w a b : Site} {Y : Finset Site}

def UniformGrid (μ : Measure (Configuration S)) (v w a : Site) (F : Configuration S → ℝ) : Prop :=
  ∀ (N : ℕ) (q : ℕ → ℕ → ℕ → ℝ),
    variance (grid v w a N q F) μ ≤
      1024 * variance F μ * ∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, q i j k ^ 2

def entry (v w a : Site) (i : ℕ × ℕ × ℕ) : Site :=
  i.1 • v + (i.2.1 • w + i.2.2 • a)

private theorem code (hY : ∀ x ∈ Y, ∃ i j k : ℤ, x = b + (i • v + (j • w + k • a))) :
    ∃ (d : Site) (N : ℕ) (c : Site → ℕ × ℕ × ℕ), ∀ x ∈ Y,
      c x ∈ range N ×ˢ (range N ×ˢ range N) ∧ d + entry v w a (c x) = x := by
  choose! i j k he using hY
  let h (x : Site) := max (i x).natAbs (max (j x).natAbs (k x).natAbs)
  let m := Y.sup h
  let f (z : ℤ) := (z + m).toNat
  let c (x : Site) := (f (i x), f (j x), f (k x))
  refine ⟨b - (m • v + (m • w + m • a)), 2*m + 1, c, ?_⟩
  intro x hx
  have hm : h x ≤ m := le_sup hx
  have hi : (i x).natAbs ≤ m := (max_le_iff.mp hm).1
  have hj : (j x).natAbs ≤ m := (max_le_iff.mp (max_le_iff.mp hm).2).1
  have hk : (k x).natAbs ≤ m := (max_le_iff.mp (max_le_iff.mp hm).2).2
  constructor
  · simp only [c, mem_product, mem_range, f]
    omega
  · have hf (z : ℤ) (hz : z.natAbs ≤ m) : (f z : ℤ) = z + m := by unfold f; omega
    unfold c entry
    simp only [← natCast_zsmul, hf _ hi, hf _ hj, hf _ hk, add_smul]
    refine Eq.trans ?_ (he x hx).symm
    abel

omit [MeasurableSpace S] in
private theorem array_extension (hY : ∀ x ∈ Y, ∃ i j k : ℤ, x = b + (i • v + (j • w + k • a)))
    (q : Site → ℝ) (F : Configuration S → ℝ) :
    ∃ (d : Site) (N : ℕ) (u : ℕ → ℕ → ℕ → ℝ),
      (∑ x ∈ Y, q x • shift x F) = shift d (grid v w a N u F) ∧
        (∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, u i j k ^ 2) = ∑ x ∈ Y, q x ^ 2 := by
  obtain ⟨d, N, c, hc⟩ := code hY
  let R := range N ×ˢ (range N ×ˢ range N)
  let Z := Y.image c
  let p (i : ℕ × ℕ × ℕ) := d + entry v w a i
  let w' (i : ℕ × ℕ × ℕ) := if i ∈ Z then q (p i) else 0
  have he (x) (hx : x ∈ Y) : p (c x) = x := (hc x hx).2
  have hf (x) (hx : x ∈ Y) : w' (c x) = q x := by
    rw [show w' (c x) = q (p (c x)) from ite_eq_left (mem_image_of_mem c hx), he _ hx]
  have hi : Set.InjOn c Y := fun x hx y hy h =>
    (he _ hx).symm.trans ((congrArg p h).trans (he _ hy))
  have hs : Z ⊆ R := image_subset_iff.mpr fun x hx => (hc x hx).1
  refine ⟨d, N, fun i j k => w' (i,j,k), ?_, ?_⟩
  · calc
      _ = ∑ i ∈ Z, w' i • shift (p i) F := by
        rw [show Z = Y.image c by rfl, sum_image hi]
        exact sum_congr rfl fun x hx => by rw [he _ hx, hf _ hx]
      _ = ∑ i ∈ R, w' i • shift (p i) F := sum_subset hs fun i _ h => by simp [w', h]
      _ = _ := by
        simp only [R, sum_product, p, entry, grid, weighted, shift_sum, shift_smul, shift_shift]
  · calc
      _ = ∑ i ∈ R, w' i ^ 2 := by simp only [R, sum_product]
      _ = ∑ i ∈ Z, w' i ^ 2 := (sum_subset hs fun i _ h => by simp [w', h]).symm
      _ = _ := by
        rw [show Z = Y.image c by rfl, sum_image hi]
        exact sum_congr rfl fun x hx => by rw [hf _ hx]

omit [IsFiniteMeasure μ] in
theorem UniformGrid.coset (h : UniformGrid μ v w a F)
    (hμ : IsReflectionPositiveState μ) (hF : MemLp F 2 μ)
    (hY : ∀ x ∈ Y, ∃ i j k : ℤ, x = b + (i • v + (j • w + k • a))) (q : Site → ℝ) :
    variance (∑ x ∈ Y, q x • shift x F) μ ≤
      1024 * variance F μ * ∑ x ∈ Y, q x ^ 2 := by
  obtain ⟨d, N, u, he, hs⟩ := array_extension hY q F
  have hm : MemLp (grid v w a N u F) 2 μ :=
    memLp_finsetSum' _ fun i _ => mem_shift hμ _ (memLp_finsetSum' _ fun j _ =>
      mem_shift hμ _ (memLp_finsetSum' _ fun k _ => mem_shift hμ _ (hF.const_smul _)))
  rw [he, var_shift hμ d hm, ← hs]
  exact h N u

theorem variance_triangle {ι : Type*} {R : Finset ι} {U : ι → Configuration S → ℝ}
    (h : ∀ i ∈ R, MemLp (U i) 2 μ) :
    variance (∑ i ∈ R, U i) μ ≤ (R.card : ℝ) * ∑ i ∈ R, variance (U i) μ := by
  have hu (i) (hi : i ∈ R) (j) (hj : j ∈ R) :
      2 * covariance (U i) (U j) μ ≤ variance (U i) μ + variance (U j) μ := by
    have hh := variance_nonneg (U i - U j) μ
    rw [variance_sub (h i hi) (h j hj)] at hh
    linarith only [hh]
  have he := sum_le_sum fun i hi => sum_le_sum (hu i hi)
  rw [variance_sum' h]
  simp only [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] at he
  linarith only [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Spatial
end
