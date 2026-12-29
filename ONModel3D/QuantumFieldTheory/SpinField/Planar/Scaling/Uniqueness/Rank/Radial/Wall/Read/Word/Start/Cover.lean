module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Start.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Record

/-! Unbounded readings give diverging dyadic records. Once those records
propagate, the previous dyadic scale controls the history and the next
one controls the normalization at any intermediate lattice width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Start

open Filter StatisticalMechanics
open NonGaussian (betaChi)
open Thermal.Bond (D width D_antitone D_pos)
open Thermal.Bond.Single.Barrier.Compact (Retained)

variable {ν : Thermal.Bond.State} {ρ γ : ℝ}

private theorem envelope_bound (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 < ρ)
    {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 2*x) :
    y^ρ * D ν y ≤ 2^ρ * (x^ρ * D ν x) := by
  rw [← mul_assoc,← Real.mul_rpow zero_le_two hx.le]
  exact mul_le_mul (Real.rpow_le_rpow (hx.le.trans hxy) hy hρ.le)
    (D_antitone hν hxy) (D_pos hν _).le (by positivity)

private theorem records (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 < ρ)
    (hb : ∃ u : ℕ → ℕ, StrictMono u ∧ Tendsto
      (fun i => width 1 (u i) ^ ρ * D ν (width 1 (u i))) atTop atTop) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      Tendsto (fun i => price ρ (D ν) 1 (k i)) atTop atTop ∧
      ∀ i, record ρ (D ν) 1 (k i) := by
  classical
  obtain ⟨u,hu,hb⟩ := hb
  let p := price ρ (D ν) 1
  have he (i : ℕ) : ∃ j, (i:ℝ) ≤ p j := by
    obtain ⟨n,hn,hx⟩ := ((hu.tendsto_atTop.eventually (eventually_ge_atTop 4)).and
      (hb.eventually (eventually_ge_atTop ((2:ℝ)^ρ * i)))).exists
    have hl : 1 ≤ width 1 (u n) := by
      rw [width,one_mul,le_div_iff₀ (by positivity),one_mul]
      exact_mod_cast hn
    obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near hl (one_lt_two : (1:ℝ)<2)
    refine ⟨j,?_⟩
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^ρ)
    rw [pow_succ'] at hj'
    simpa only [p,price,Nat.cast_one,mul_one] using hx.trans
      (envelope_bound hν hρ (by positivity) hj hj'.le)
  let k := fun i => Nat.find (he i)
  have hq : Tendsto (fun i => p (k i)) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.find_spec (he i)) tendsto_natCast_atTop_atTop
  refine ⟨k,tendsto_atTop.mpr ?_,hq,?_⟩
  · intro n
    obtain ⟨l,_,hl⟩ := Finset.exists_max_image (Finset.range (n+1)) p
      ⟨n,Finset.mem_range.mpr (Nat.lt_succ_self _)⟩
    filter_upwards [hq.eventually (eventually_gt_atTop (p l))] with i hi
    exact le_of_not_gt fun h => hi.not_ge (hl _ (Finset.mem_range.mpr (Nat.lt_succ_of_lt h)))
  intro i j hj
  rcases hj.eq_or_lt with rfl|h
  · exact le_rfl
  exact (lt_of_not_ge (Nat.find_min (he i) h)).le.trans (Nat.find_spec (he i))

theorem cover (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 < ρ) (hγ : 1 < γ)
    (hb : ∃ u : ℕ → ℕ, StrictMono u ∧ Tendsto
      (fun i => width 1 (u i) ^ ρ * D ν (width 1 (u i))) atTop atTop)
    (h : ∀ v : ℕ → ℕ, Tendsto v atTop atTop →
      Tendsto (fun i => price ρ (D ν) 1 (v i)) atTop atTop →
      (∀ i, record ρ (D ν) 1 (v i)) →
      ∃ i, γ*price ρ (D ν) 1 (v i) ≤ price ρ (D ν) 1 (v i+1)) :
    ∃ K > (0:ℝ), ∀ᶠ n : ℕ in atTop, Retained ν ρ K n := by
  obtain ⟨k,hk,hp,hr⟩ := records hν hρ hb
  have hs := propagate (B := fun _ => price ρ (D ν) 1) hγ hk hp hr
    (fun _ v _ => h v)
  obtain ⟨i,hi,hb⟩ := (hs.and (hp.eventually (eventually_ge_atTop 1))).exists
  let C := (2:ℝ)^ρ
  have hC : 1 ≤ C := Real.one_le_rpow one_le_two hρ.le
  have hC' : 0 < C := zero_lt_one.trans_le hC
  refine ⟨C*C,mul_pos hC' hC',?_⟩
  obtain ⟨N,hN⟩ := exists_nat_ge (4*(2:ℝ)^(k i))
  filter_upwards [eventually_ge_atTop N] with n hn
  let R := width 1 n
  have hR : (2:ℝ)^(k i) ≤ R := by
    unfold R width
    rw [one_mul,le_div_iff₀ (by positivity),mul_comm]
    exact hN.trans (Nat.cast_le.mpr hn)
  have hr₀ : 1 ≤ R := (one_le_pow₀ one_le_two).trans hR
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near hr₀ (one_lt_two : (1:ℝ)<2)
  have hk' : k i ≤ j := Nat.lt_succ_iff.mp
    ((pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp (hR.trans_lt hj'))
  have hL : price ρ (D ν) 1 j ≤ C * (R^ρ * D ν R) := by
    refine ((hi (j+1) (hk'.trans (Nat.le_succ _))).1 j (Nat.le_succ _)).trans ?_
    simpa only [price,Nat.cast_one,mul_one,C] using
      envelope_bound hν hρ (zero_lt_one.trans_le hr₀) hj'.le
        (show (2:ℝ)^(j+1) ≤ 2*R by rw [pow_succ']; exact mul_le_mul_of_nonneg_left hj zero_le_two)
  have hU : C * price ρ (D ν) 1 j ≤ C*C * R^ρ * D ν R := by
    exact (mul_le_mul_of_nonneg_left hL hC'.le).trans_eq (by ring)
  refine ⟨?_,fun t ht ht' => ?_⟩
  · exact hb.trans (((hi j hk').1 _ hk').trans
      ((le_mul_of_one_le_left (mul_nonneg (by positivity) (D_pos hν _).le) hC).trans hU))
  rcases le_total t ((2:ℝ)^j) with h₁|h₁
  · refine le_trans ?_ hU
    simpa only [price,C,Nat.cast_one,mul_one,mul_assoc] using
      history hρ (D_antitone hν) (fun r => (D_pos hν r).le) zero_lt_one
        (show record ρ (D ν) 1 j from (hi j hk').1) t (by simpa using ht) (by simpa using h₁)
  rw [pow_succ'] at hj'
  exact (envelope_bound hν hρ (by positivity) h₁ (ht'.trans hj'.le)).trans
    (by simpa only [C,price,Nat.cast_one,mul_one] using hU)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Start
end
