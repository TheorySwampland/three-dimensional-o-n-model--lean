module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Summation.Parameter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Difference.Sample
public import Mathlib.Algebra.Order.Archimedean.Basic

/-! # Passing from dyadic rectangles to all positive widths -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Summation

open Filter
open scoped Topology

variable {ι X E : Type*} {a : ℝ}

/-- The bounded factor of a dyadic width. -/
abbrev UnitBand (a : ℝ) : Type := ↥(Set.Icc a (2*a))

def widths (n : ι → ℕ) (u : ι → UnitBand a) : ι → ℝ :=
  fun i => Difference.width (u i).val (n i)

theorem widths_pos (ha : 0 < a) (n : ι → ℕ) (u : ι → UnitBand a) (i : ι) :
    0 < widths n u i := Difference.width_pos (ha.trans_le (u i).property.1) _

theorem widths_le (ha : 0 < a) (n : ι → ℕ) (u : ι → UnitBand a) (i : ι) :
    widths n u i ≤ 2*a := by
  have hu := ha.trans_le (u i).property.1
  have hl := Difference.width_le hu.le (Nat.zero_le (n i))
  rw [pow_zero,mul_one] at hl
  exact hl.trans (u i).property.2

theorem exists_width (_ha : 0 < a) {x : ℝ} (hx : 0 < x) {N : ℕ}
    (hN : x ≤ Difference.width (2*a) N) :
    ∃ n : ℕ, N ≤ n ∧ ∃ u : UnitBand a, x = Difference.width u.val n := by
  have ht : (2:ℝ)^N ≤ (2*a)/x := by
    rw [le_div_iff₀ hx,mul_comm]
    exact (le_div_iff₀ (by positivity : (0:ℝ) < 2^N)).mp hN
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near
    ((one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans ht) (by norm_num : (1:ℝ) < 2)
  have hl : N ≤ n := by
    by_contra! h
    exact hn'.not_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show n+1 ≤ N from h)).trans ht)
  rw [le_div_iff₀ hx] at hn
  rw [div_lt_iff₀ hx,pow_succ] at hn'
  refine ⟨n,hl,⟨2^n*x,by constructor <;> linarith⟩,?_⟩
  exact (mul_div_cancel_left₀ _ (by positivity : (2:ℝ)^n ≠ 0)).symm

/-- Any positive width vector sufficiently near the origin has a
representation with every dyadic index beyond its prescribed threshold. -/
theorem eventually_widths [Finite ι] (ha : 0 < a) (N : ι → ℕ) :
    ∀ᶠ x in 𝓝[Set.pi Set.univ (fun _ : ι => Set.Ioi (0:ℝ))] (0 : ι → ℝ),
      ∃ n : ι → ℕ, N ≤ n ∧ ∃ u : ι → UnitBand a, x = widths n u := by
  have h (i : ι) : ∀ᶠ x in 𝓝 (0 : ι → ℝ), x i < Difference.width (2*a) (N i) :=
    (continuous_apply i).continuousAt.eventually
      (eventually_lt_nhds (Difference.width_pos (by positivity : 0 < 2*a) (N i)))
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_all.mpr h)] with x hx hx'
  have he (i : ι) : ∃ n : ℕ, N i ≤ n ∧ ∃ u : UnitBand a, x i = Difference.width u.val n :=
    exists_width ha (hx i (Set.mem_univ _)) (hx' i).le
  choose n hn he' using he
  choose u hu using he'
  exact ⟨n,hn,u,funext hu⟩

/-- There is no condition on relative rates of approach to zero. -/
theorem uniform_widths [Finite ι] [UniformSpace E] {F : (ι → ℝ) → X → E} {g : X → E}
    (ha : 0 < a)
    (h : TendstoUniformly (fun n (p : (ι → UnitBand a) × X) => F (widths n p.1) p.2)
      (fun p => g p.2) atTop) :
    TendstoUniformly F g (𝓝[Set.pi Set.univ (fun _ : ι => Set.Ioi (0:ℝ))] 0) := by
  intro v hv
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h v hv)
  filter_upwards [eventually_widths ha N] with x hx y
  obtain ⟨n,hn,u,rfl⟩ := hx
  exact hN n hn (u,y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Summation
end
