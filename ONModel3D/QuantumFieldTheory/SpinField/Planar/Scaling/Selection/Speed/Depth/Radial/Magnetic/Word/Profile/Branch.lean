module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Tracks

/-! The branch is determined by its constant term. The square identity
on the limiting arc is needed only through the requested degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile

open Finset Filter WordJet PowerSeries
open scoped Topology

variable {σ α : Type*} {l : Filter σ} {k : ℕ}
    {p q : σ → Direction} {P Q : PowerSeries ℂ}
    {s : Finset α} {f : α → σ → Direction} {F : α → PowerSeries ℂ}

namespace Tracks

private theorem root_coeff {K : Type} [Field K] [CharZero K] (z w : PowerSeries K)
    (hw : coeff 0 w = 1) (n : ℕ) (he : coeff (n+1) (w*w) = coeff (n+1) z) :
    coeff (n+1) w = (coeff (n+1) z -
      ∑ i ∈ range n, coeff (i+1) w * coeff (n-i) w) / 2 := by
  rw [← he,coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ,sum_range_succ',Nat.sub_self,Nat.sub_zero,hw]
  simp only [Nat.add_sub_add_right,mul_one,one_mul]
  rw [eq_div_iff (by norm_num : (2:K) ≠ 0),mul_two,eq_sub_iff_add_eq]
  ac_rfl

theorem root (h : Tracks l k p P) (h₀ : ∀ᶠ s in l, coeff 0 (p s) = 1)
    (hQ : coeff 0 Q = 1) (hq : ∀ j ≤ k, coeff j (Q*Q) = coeff j P) :
    Tracks l k (fun s => referenceRoot (p s)) Q := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero =>
      rw [hQ]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h₀] with t ht
      rw [referenceRoot_unit ht,Complex.ofReal_one]
    | succ n =>
      rw [root_coeff P Q hQ n (hq _ hj)]
      have hu : Tendsto (fun s => ∑ i ∈ range n,
          Complex.ofReal (coeff (i+1) (referenceRoot (p s))) * Complex.ofReal (coeff (n-i) (referenceRoot (p s))))
          l (𝓝 (∑ i ∈ range n, coeff (i+1) Q * coeff (n-i) Q)) := by
        refine tendsto_finsetSum _ fun i hi => ?_
        have := mem_range.mp hi
        exact (ih (i+1) (by omega) (by omega)).mul (ih (n-i) (by omega) (by omega))
      refine (((h _ hj).sub hu).div_const 2).congr' ?_
      filter_upwards [h₀] with s hs
      rw [root_coeff (p s) _ (referenceRoot_unit hs) n (by rw [referenceRoot_square hs])]
      simp only [Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_sum,
        Complex.ofReal_mul,Complex.ofReal_ofNat]

theorem forecast {u : σ → Input} {D V N : PowerSeries ℂ}
    (hd : Tracks l k (fun s => (u s).density) D)
    (hu : Tracks l k (fun s => (u s).pair) P)
    (hn : Tracks l k (fun s => (u s).marked) N)
    (hD : coeff 0 D = 1) (hV : coeff 0 V = 1)
    (hv : ∀ j ≤ k, coeff j (V*V) = coeff j P) :
    Tracks l k (fun s => (u s).forecast.f) ((D * V)⁻¹ * N) := by
  have he : constantCoeff (D * V) ≠ 0 := by
    rw [map_mul,← coeff_zero_eq_constantCoeff_apply,← coeff_zero_eq_constantCoeff_apply V,
      hD,hV,one_mul]
    exact one_ne_zero
  exact ((hd.mul (hu.root (.of_forall fun s => (u s).pair_zero) hV hv)).inv he).mul hn

end Tracks

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile
end
