module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Erase.Decay
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite tests of the letter law suffice for transfer of two-sided
magnetic correlation through private reports and entrywise limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Mixing

open Reference Reading Finset UniqueCFT.Report Filter Erase
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A]
    {V : Finset Site} {p q : Letters A} {c C : ℝ}

def mean (q : Letters A) (V : Finset Site) (f : (↥V → A) → ℝ) :=
  ∑ x, entries q V x * f x

def second (q : Letters A) (V : Finset Site) (f : (↥V → A) → ℝ) :=
  Real.sqrt (mean q V fun x => f x ^ 2)

theorem mean_nonneg (q : Letters A) (f : (↥V → A) → ℝ) :
    0 ≤ mean q V fun x => f x ^ 2 :=
  sum_nonneg fun _ _ => mul_nonneg MeasureTheory.measureReal_nonneg (sq_nonneg _)

def Cross (q : Letters A) (V : Finset Site) (f g : (↥V → A) → ℝ) (c : ℝ) : Prop :=
  |mean q V (fun x => f x * g x) - mean q V f * mean q V g| ≤ c * second q V f * second q V g

/-- The two radii are offset so the ratio is preserved exactly
under a private block step. -/
def Bound (q : Letters A) (C : ℝ) : Prop :=
  ∀ n D : ℕ, 0 < D → n < D → ∀ (V : Finset Site) (f g : (↥V → A) → ℝ),
    Reads (protectedSites V (box n)) f → Reads (protectedSites V (box D))ᶜ g →
      Cross q V f g (C * Real.sqrt ((n+1:ℝ)/D))

theorem disjoint {n D : ℕ} (h : n ≤ D) (V : Finset Site) :
    Disjoint (protectedSites V (box n)) (protectedSites V (box D))ᶜ := by
  have hm : Monotone box :=
    monotone_nat_of_le_succ StatisticalMechanics.PhaseDiagram.Pressure.box_succ
  refine Finset.disjoint_left.mpr fun i hi hj => mem_compl.mp hj ?_
  exact mem_filter.mpr ⟨mem_univ i,hm h (mem_filter.mp hi).2⟩

variable {ι : Type*} {l : Filter ι} {u : ι → Letters A}

theorem mean_limit (he : ∀ W z, Tendsto (fun i => entries (u i) W z) l (𝓝 (entries q W z)))
    (V : Finset Site) (f : (↥V → A) → ℝ) :
    Tendsto (fun i => mean (u i) V f) l (𝓝 (mean q V f)) :=
  tendsto_finsetSum _ fun x _ => (he V x).mul_const (f x)

theorem Bound.limit [l.NeBot]
    (he : ∀ W z, Tendsto (fun i => entries (u i) W z) l (𝓝 (entries q W z)))
    (hu : ∀ᶠ i in l, Bound (u i) C) : Bound q C := by
  intro n D hD hn V f g hf hg
  exact le_of_tendsto_of_tendsto ((mean_limit he V (fun x => f x * g x)).sub
    ((mean_limit he V f).mul (mean_limit he V g))).abs
    (((mean_limit he V (fun x => f x ^ 2)).sqrt.const_mul
      (C * Real.sqrt ((n+1:ℝ)/D))).mul (mean_limit he V (fun x => g x ^ 2)).sqrt)
    (hu.mono fun _ h => h n D hD hn V f g hf hg)

variable [MeasurableSingletonClass A] [Nonempty A]
    {b : ℕ} {K : Channel b A} (hk : K.push q = q)

theorem inside (V : Finset Site) (n : ℕ) :
    protectedSites V (cubes.box n) ⊆ protectedSites V (box n) := by
  have hm : cubes.box n ⊆ box n := by
    cases n with
    | zero => exact empty_subset _
    | succ n => exact StatisticalMechanics.PhaseDiagram.Pressure.box_succ n
  exact fun i hi => mem_filter.mpr ⟨mem_univ i,hm (mem_filter.mp hi).2⟩

theorem Bound.mixing (h : Bound q C) (hC : 1 ≤ C) : Erase.Mixing hk 2 C := by
  intro n R hR V _ f hf hz g hg
  have hr : 0 < (R:ℝ) := by exact_mod_cast hR
  have h₁ := size_nonneg (marginal hk V) f
  have h₂ := size_nonneg (marginal hk V) g
  rcases lt_or_ge n (R^2) with hn | hn
  · have hf' : Reads (protectedSites V (box n)) f :=
      fun x y he => hf x y (fun i hi => he i (inside V n hi))
    have hu := h n (R^2) (pow_pos hR _) hn V f g hf' hg
    change mean q V f = 0 at hz
    rw [Cross,hz,zero_mul,sub_zero] at hu
    refine hu.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hC)) h₁) h₂)
    rw [Nat.cast_pow,Real.sqrt_div (by positivity),Real.sqrt_sq hr.le,div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _ (inv_pos.mpr hr).le
    exact (Real.sqrt_le_iff.mpr ⟨by positivity,le_self_pow₀ (by simp) (by decide)⟩)
  have hR' : R ≤ n := (le_self_pow₀ hR (by decide : (2:ℕ) ≠ 0)).trans hn
  have ht : 1 ≤ (n+1:ℝ)*(R:ℝ)⁻¹ := by
    rw [← div_eq_mul_inv,one_le_div hr]
    exact (Nat.cast_le.mpr hR').trans (le_add_of_nonneg_right zero_le_one)
  refine (paired (marginal hk V) f g).trans ?_
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left h₁ (one_le_mul_of_one_le_of_one_le hC ht)) h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Mixing
