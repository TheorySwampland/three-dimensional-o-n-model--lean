module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Reverse.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment.Choose
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Peak

/-! Choose the last buffered cubic wall below the physical observation
radius. The small prefactor used in the prediction record cancels here. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Reverse

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed Stress.Fixed.Construction
open Displacement.Posterior
open Displacement.Report (wall)
open scoped Topology

open Bond.Single.History.Moment (heat_local)

variable {ν : Bond.State} {S : LatticeFamily} {p : RealTest} {k : ℕ} {C a : ℝ}

private theorem cancel {r n m N j : ℕ} {ρ L : ℝ} {X : Observable}
    (hr : 0 < r) (hn : 0 < n) (hN : 0 < N) (hρ : 0 < ρ) (hL : 0 < L)
    (hj : n ≤ j*N)
    (hm : normMoment m 6 (wall m ((((r:ℝ)/n)^ρ) • X)) ≤ L * (((r:ℝ)/N)^ρ)^6) :
    normMoment m 6 (wall m X) ≤ L * ((j:ℝ)^ρ)^6 := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have hbase : 0 < ((r:ℝ)/n)^ρ := by positivity
  rw [wall_coeff,normMoment_smul,abs_of_pos hbase] at hm
  have hp : ((r:ℝ)/N)^ρ ≤ ((r:ℝ)/n)^ρ * (j:ℝ)^ρ := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ hρ.le
    rw [div_mul_eq_mul_div,div_le_div_iff₀ hN' hn',mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj) hr'.le
  apply le_of_mul_le_mul_left _ (pow_pos hbase 6)
  refine hm.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp 6)
    hL.le).trans_eq ?_)
  rw [mul_pow,mul_left_comm]

theorem chosen (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hb : Bond.Recovers ν hS p) (hc : 0 < C) (hf : Dose.Transport.Flow ν k C)
    (ha : 0 < a) :
    ∃ (b : ℕ) (A B M : ℝ), Costs b A B ∧ 0 < M ∧ ∀ᶠ n : ℕ in atTop,
      ∃ m : ℕ, b ≤ m ∧ 64*m ≤ ⌊a * (n:ℝ)⌋₊ ∧ Local m (normalized ν n) ∧
        normMoment m 6 (wall m (normalized ν n)) ≤ M := by
  obtain ⟨r,A,B,K,ρ,hC,hK,hρ,hρ',hrec⟩ := record hν hS hp hb hc hf
  obtain ⟨L,hL,h⟩ := Bond.Single.History.Moment.wall_moment hC hρ hρ' hK
  let u := min a 1
  have h₀ : 0 < u := lt_min ha zero_lt_one
  obtain ⟨j,hj,hj'⟩ := Gap.fraction_covers (n := id) tendsto_id h₀
  have ht := Gap.fraction_grows (n := id) tendsto_id h₀
  refine ⟨r,A,B,L * ((j:ℝ)^ρ)^6,hC,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop r,hj',ht.eventually h,ht.eventually
    (eventually_gt_atTop 0)] with n hn hc' hn' hpos
  let N := ⌊u * (n:ℝ)⌋₊
  have hN : N ≤ n := by
    have hn₀ : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    exact Nat.cast_le.mp ((Nat.floor_le (mul_nonneg h₀.le hn₀)).trans
      (mul_le_of_le_one_left hn₀ (min_le_right _ _)))
  have hr := hC.lower
  obtain ⟨hX,h₁,h₂⟩ := hrec n hn
  obtain ⟨m,hm,hm',h₃⟩ := hn' _ hX h₁ (fun s hs hs' => h₂ s hs (hs'.trans hN))
  refine ⟨m,hm,hm'.trans (Nat.floor_mono
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n))),?_,?_⟩
  · exact ((heat_local ν).mono (by omega : 1 ≤ m)).smul _
  exact cancel (by omega : 0 < r) (by omega : 0 < n) hpos hρ hL hc' h₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Reverse
