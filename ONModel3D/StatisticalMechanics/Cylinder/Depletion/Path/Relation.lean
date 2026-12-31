module

public import ONModel3D.StatisticalMechanics.Cylinder.Depletion.Path.Integral

/-! A comparison that survives any prescribed prefix of a path. The
prefix is essential when the residual field is expanded into further
open paths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Path

open Filter MeasureTheory FixedCenter.Large
open scoped Topology

structure Weights (I : Type) (Ω : Type*) [TopologicalSpace Ω] where
  x : Ω → I → ℝ
  left : Ω → ℝ
  right : Ω → ℝ
  amplitudes : ∀ σ, x σ ∈ Set.Icc 0 1
  nonneg : ∀ σ, 0 ≤ left σ
  continuous : Continuous x
  continuous_left : Continuous left
  continuous_right : Continuous right

variable {I : Type} [DecidableEq I] {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]

structure Relation (μ : Measure Ω) (w : Weights I Ω) (f g : (I → ℝ) → ℝ) : Prop where
  left : Continuous f
  right : Continuous g
  bound : ∀ l : List I,
    (∫ σ, w.left σ * S l f (w.x σ) ∂μ) ≤ ∫ σ, w.right σ * S l g (w.x σ) ∂μ

namespace Relation

variable {μ : Measure Ω} {w : Weights I Ω} {f g h : (I → ℝ) → ℝ}

theorem const_mul (hr : Relation μ w f g) {a : ℝ} (ha : 0 ≤ a) :
    Relation μ w (fun x => a * f x) (fun x => a * g x) := by
  refine ⟨continuous_const.mul hr.left,continuous_const.mul hr.right,fun l => ?_⟩
  simp only [S_const_mul, mul_left_comm _ a, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hr.bound l) ha

theorem sweep (hr : Relation μ w f g) (i : I) :
    Relation μ w (Wick.sweep i f) (Wick.sweep i g) := by
  refine ⟨Wick.continuous_sweep i hr.left, Wick.continuous_sweep i hr.right, fun l => ?_⟩
  simpa only [S_append, S] using hr.bound (l ++ [i])

variable [OpensMeasurableSpace Ω] [CompactSpace Ω] [IsFiniteMeasure μ]

theorem of_le (hr : Relation μ w f g) (hh : Continuous h)
    (hle : ∀ x ∈ Set.Icc 0 1, h x ≤ f x) : Relation μ w h g := by
  refine ⟨hh,hr.right,fun l => le_trans ?_ (hr.bound l)⟩
  have hi (a : (I → ℝ) → ℝ) (ha : Continuous a) :
      Integrable (fun σ => w.left σ * S l a (w.x σ)) μ :=
    (w.continuous_left.mul ((continuous_S l ha).comp w.continuous)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  exact integral_mono (hi h hh) (hi f hr.left) fun σ =>
    mul_le_mul_of_nonneg_left (S_mono l hh hr.left hle (w.amplitudes σ)) (w.nonneg σ)

theorem sum {J : Type*} (s : Finset J) {a b : J → (I → ℝ) → ℝ}
    (hr : ∀ i, Relation μ w (a i) (b i)) :
    Relation μ w (fun x => ∑ i ∈ s, a i x) (fun x => ∑ i ∈ s, b i x) := by
  refine ⟨continuous_finsetSum _ (fun i _ => (hr i).left),
    continuous_finsetSum _ (fun i _ => (hr i).right),fun l => ?_⟩
  simp only [S_sum l s (fun i => (hr i).left), S_sum l s (fun i => (hr i).right),
    Finset.mul_sum]
  rw [integral_finsetSum,integral_finsetSum]
  · exact Finset.sum_le_sum fun i _ => (hr i).bound l
  · exact fun i _ => (w.continuous_right.mul ((continuous_S l (hr i).right).comp
      w.continuous)).integrable_of_hasCompactSupport (.of_compactSpace _)
  · exact fun i _ => (w.continuous_left.mul ((continuous_S l (hr i).left).comp
      w.continuous)).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Domination of the partial sums only on physically allowed amplitudes. -/
def Bounded (a : ℕ → (I → ℝ) → ℝ) : Prop :=
  ∃ H : (I → ℝ) → ℝ, Continuous H ∧
    ∀ n x, x ∈ Set.Icc 0 1 → |∑ k ∈ Finset.range n, a k x| ≤ H x

theorem series {a b : ℕ → (I → ℝ) → ℝ} (hr : ∀ n, Relation μ w (a n) (b n))
    (hf : Continuous f) (hg : Continuous g)
    (ha : ∀ x, HasSum (fun n => a n x) (f x)) (hb : ∀ x, HasSum (fun n => b n x) (g x))
    (ha' : Bounded a) (hb' : Bounded b) : Relation μ w f g := by
  obtain ⟨F,hF,hF'⟩ := ha'
  obtain ⟨G,hG,hG'⟩ := hb'
  have hsum (n : ℕ) := sum (Finset.range n) hr
  refine ⟨hf,hg,fun l => ?_⟩
  exact le_of_tendsto_of_tendsto'
    (tendsto_integral_S l w.continuous_left w.continuous w.amplitudes
      (fun n => (hsum n).left) hF hF' (fun x _ => (ha x).tendsto_sum_nat))
    (tendsto_integral_S l w.continuous_right w.continuous w.amplitudes
      (fun n => (hsum n).right) hG hG' (fun x _ => (hb x).tendsto_sum_nat))
    (fun n => (hsum n).bound l)

variable [Fintype I] {A : I → I → ℝ} {a b : I → (I → ℝ) → ℝ}

theorem walk (hA : ∀ i j, 0 ≤ A i j) (hr : ∀ i, Relation μ w (a i) (b i)) (n : ℕ) (i : I) :
    Relation μ w (Wick.walk A a n i) (Wick.walk A b n i) := by
  induction n generalizing i with
  | zero => exact (hr i).sweep i
  | succ n ih =>
    exact (sum Finset.univ (fun j => (ih j).const_mul (hA i j))).sweep i

private theorem walk_bounded (A : I → I → ℝ) (ha : ∀ i, Continuous (a i)) (i : I) :
    Bounded (fun n => Wick.walk A a n i) := by
  obtain ⟨C,hC,hb⟩ := Wick.exists_walk_le (J := A) ha 1
  have hs : Summable (fun n : ℕ => C * (1/2:ℝ)^n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
  refine ⟨fun _ => ∑' n : ℕ, C * (1/2:ℝ)^n, continuous_const, fun n x hx => ?_⟩
  have h (j : I) : |x j| ≤ 1 := by
    rw [abs_of_nonneg (show 0 ≤ x j from hx.1 j)]
    exact hx.2 j
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun k _ => hb k i x h)).trans (hs.sum_le_tsum _ (fun _ _ => by positivity)))

theorem path (hA : ∀ i j, 0 ≤ A i j) (hr : ∀ i, Relation μ w (a i) (b i)) (i : I) :
    Relation μ w (Wick.path A a i) (Wick.path A b i) := by
  have ha (j) := (hr j).left
  have hb (j) := (hr j).right
  exact series (fun n => walk hA hr n i)
    (Wick.continuous_path ha i) (Wick.continuous_path hb i)
    (fun x => (Wick.summable_walk ha i x).hasSum) (fun x => (Wick.summable_walk hb i x).hasSum)
    (walk_bounded A ha i) (walk_bounded A hb i)

end Relation
end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Path
end
