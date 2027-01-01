module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Weak
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Cutting at the first occupied sphere delays the product of two absolutely summable series by one shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Finset Module
open scoped Classical

variable {J ι : Type} [CommRing J] [Algebra ℝ J]
    {a b : ℕ → J} {s t : J}

def delay (a b : ℕ → J) (n : ℕ) := ∑ i ∈ range n, a i * b (n-(i+1))

namespace Sums

theorem delay_real {p q : ℕ → ℝ} {v w : ℝ}
    (hp : HasSum p v) (hq : HasSum q w) :
    HasSum (delay p q) (v*w) := by
  have he := hasSum_sum_range_mul_of_summable_norm hp.summable.norm hq.summable.norm
  rw [hp.tsum_eq,hq.tsum_eq] at he
  rw [← hasSum_nat_add_iff' 1]
  simpa only [delay,Nat.add_sub_add_right,sum_range_one,range_zero,sum_empty,sub_zero] using he

theorem convolve [FiniteDimensional ℝ J] (ha : Sums a s) (hb : Sums b t) :
    Sums (delay a b) (s*t) := by
  intro μ
  let e := finBasis ℝ J
  let L := fun i => μ.comp (LinearMap.mul ℝ J (e i))
  have he (x y : J) : μ (x*y) = ∑ i, e.coord i x * L i y := by
    have h := congrArg (fun z => μ (z*y)) (e.sum_repr x)
    simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,
      ← Basis.coord_apply,smul_eq_mul] at h
    exact h.symm
  rw [he]
  have hu := hasSum_sum (s := Finset.univ) fun i _ => delay_real (ha (e.coord i)) (hb (L i))
  refine hu.congr_fun fun n => ?_
  simp only [delay,map_sum,he]
  exact Finset.sum_comm

theorem exists_sum [FiniteDimensional ℝ J]
    (h : ∀ μ : Dual ℝ J, Summable fun n => μ (a n)) :
    ∃ x, Sums a x := by
  let e := finBasis ℝ J
  refine ⟨∑ i, (∑' n, e.coord i (a n)) • e i,fun μ => ?_⟩
  simp only [map_sum,map_smul,smul_eq_mul]
  refine (hasSum_sum (s := Finset.univ) fun i _ => (h (e.coord i)).hasSum.mul_right
    (μ (e i))).congr_fun fun n => ?_
  simpa only [map_sum,map_smul,← Basis.coord_apply,smul_eq_mul] using (congrArg μ (e.sum_repr (a n))).symm

end Sums

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
