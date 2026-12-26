module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Series.Source.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Limit.Transfer
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm

/-! Exponential sources for a bounded-degree table. The degree bound
allows a fixed finite range in the binomial approximation. Half-plane
positivity then passes to the pointwise limit, including at zeros. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent

open Filter Stable
open scoped Topology

variable {I : Type} {m : ℕ} {F : Data I}

private theorem coefficient_limit (a : ℂ) (i : ℕ) :
    Tendsto (fun N : ℕ => (N.choose i : ℂ) * (a / N)^i) atTop (𝓝 (a^i / i.factorial)) := by
  have h : Tendsto (fun N : ℕ => (N:ℝ) * (N:ℝ)⁻¹) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact (mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')).symm
  have h' := (ProbabilityTheory.tendsto_choose_mul_pow_atTop
    (p := fun N => (N:ℝ)⁻¹) i h).ofReal.mul_const (a^i)
  simp only [one_pow,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_natCast,one_div_mul_eq_div] at h'
  refine h'.congr fun N => ?_
  rw [div_eq_mul_inv,mul_pow]
  ring

theorem Capped.tendsto_gen (hc : Capped m F) (sign : Bool) (x : I) (a : ℂ) (p n : List I) :
    Tendsto (fun N : ℕ => gen F (List.replicate N (a / (N:ℂ),sign,x)) p n)
      atTop (𝓝 (Descent.addSource m F sign x a p n)) := by
  refine (tendsto_finsetSum (Finset.range (m+1)) fun i _ =>
    (coefficient_limit a i).mul_const (Descent.insert F sign x i p n)).congr' ?_
  filter_upwards [eventually_ge_atTop m] with N hN
  rw [gen_replicate]
  simp only [mul_assoc]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) fun i _ hi => ?_
  have hi' : m < i := Nat.le_of_not_lt (mt Finset.mem_range.mpr hi)
  rw [hc.insert_zero sign x hi',mul_zero,mul_zero]

/-- No symmetry of the table is required, so the construction can be
iterated after earlier sources have broken charge neutrality. -/
theorem Capped.halfPlane (hc : Capped m F) (hh : HalfPlane (fun _ => True) F)
    (sign : Bool) (x : I) {a : ℂ} (ha : 0 ≤ a.re) :
    HalfPlane (fun _ => True) (Descent.addSource m F sign x a) := by
  refine HalfPlane.of_tendsto (L := atTop (α := ℕ))
    (F := fun N => gen F (List.replicate N (a / (N:ℂ),sign,x))) ?_
    (fun p n _ _ => hc.tendsto_gen sign x a p n)
  refine Eventually.of_forall fun N => hh.gen ?_
  intro b hb
  obtain rfl := (List.mem_replicate.mp hb).2
  exact ⟨by rw [Complex.div_natCast_re]; exact div_nonneg ha (Nat.cast_nonneg _),trivial⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent
