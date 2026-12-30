module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Tangent.Truncated
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! The compact temperature table may be taken arbitrarily
large after the separation of the two bonds is fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Tangent

open Critical Collision Finset Filter MeasureTheory
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Insertion (Base centered centered_continuous centered_mean)
open Exterior.Forest (Spaced)
open Dose.Prediction (Clear)
open Reheat (row)
open Detect (Row)
open Stress
open Stress.Fixed hiding gibbsAverage gibbsAverage_finite
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {M R r : ℕ} {t δ C D A : ℝ} {z : Fin 2 → LatticeBond}

theorem pair_reduction (b : Base ν S hS p) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M : ℕ in atTop, ∀ᶠ R : ℕ in atTop,
      ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ z : Fin 2 → LatticeBond, Spaced R δ z →
      |pairTable ν (4*M) R t z - (Unit.p ν R)⁻¹^2 * edgePair (row (Unit.T ν) t R) z| ≤ ε := by
  obtain ⟨_,_,hk,hf⟩ := b.flow
  obtain ⟨C,D,_,hD,htr⟩ := Insertion.truncates
  obtain ⟨a,B,ha,_,hB,hu⟩ := Insertion.unit_ratio b.free b.nonzero b.recovers
  obtain ⟨N,l₀,n₀,hN,_,hbond⟩ := Insertion.bond_reach b.free b.nonzero b.recovers hk hf
    zero_le_one (A := 1) one_pos
  let q := δ/20
  have hq : 0 < q := by unfold q; positivity
  let F := N * (B * (1/q)^a)
  have hsmall : Tendsto (fun M : ℕ => (D+D^2)*C^2 * (2/(M:ℝ))^(1/2:ℝ) * F^2)
      atTop (𝓝 0) := by
    have h₁ := (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).rpow_const
      (p := (1/2:ℝ)) (.inr (by norm_num))
    rw [Real.zero_rpow (by norm_num)] at h₁
    simpa using! (h₁.const_mul ((D+D^2)*C^2)).mul_const (F^2)
  filter_upwards [hsmall.eventually_le_const hε,eventually_ge_atTop 4] with M hM hM'
  have hqR := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hq
  filter_upwards [Insertion.eventual_row b.free b.nonzero b.recovers 1,
    eventually_ge_atTop n₀,hqR.eventually_ge_atTop (max 1 l₀),
    eventually_gt_atTop 0] with R hrow hRn hRq hR t ht z hspace
  let r := ⌈q * (R:ℝ)⌉₊
  have hμ := hrow t ht
  have hR' : (0:ℝ) < R := Nat.cast_pos.mpr hR
  have hr₁ : q * R ≤ r := Nat.le_ceil _
  have hr₂ : (r:ℝ) ≤ q * R + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hq₀ : 1 ≤ q * R := (le_max_left _ _).trans hRq
  have hr₀ : 0 < r := Nat.cast_pos.mp (zero_lt_one.trans_le (hq₀.trans hr₁))
  have hrl : l₀ ≤ r := Nat.cast_le.mp (((le_max_right _ _).trans hRq).trans hr₁)
  have hqδ : δ * R = 20 * (q * R) := by unfold q; ring
  have hδR : δ * R ≤ R := mul_le_of_le_one_left hR'.le hδ'
  have hrR' : 4 * (r:ℝ) ≤ R := by linarith only [hr₂,hq₀,hqδ,hδR]
  have hrR : r ≤ R := by exact_mod_cast (by linarith only [hrR',hr₁,hq₀] : (r:ℝ) ≤ R)
  have hclear : Clear (fun i => (z i).1) (fun _ => r) univ := by
    intro i _
    refine ⟨hr₀,fun j hij => ?_⟩
    have h := hspace.2 i j hij
    rw [dist_eq_norm]
    refine lt_of_lt_of_le ?_ h
    rw [hqδ]
    linarith only [hr₂,hq₀]
  have hin (i) : move (z i).1 (box (4*r)) ⊆ box (2*R) := by
    intro x hx
    obtain ⟨u,hu',rfl⟩ := mem_map.mp hx
    refine mem_box_norm.mpr ((norm_add_le _ _).trans ((add_le_add
      (mem_box_norm.mp (hspace.1 i)) (mem_box_norm.mp hu')).trans ?_))
    push_cast
    linarith only [hrR']
  have hb (j) := hbond R hRn t ht _ hμ j r hrl (by rw [one_mul]; exact Nat.cast_le.mpr hrR)
  have hp := Unit.p_pos b.free R
  have hP := Unit.p_pos b.free r
  refine (pair_error b htr hμ hR hM' hspace.1 hclear hin hb).trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2) (by positivity)).trans hM)
  rw [div_le_iff₀ hp]
  unfold F
  rw [mul_assoc N]
  refine mul_le_mul_of_nonneg_left ((hu r R hr₀ hrR).trans ?_) hN.le
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) ?_ (by linarith only [ha])) (zero_le_one.trans hB)) hp.le
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hr₀) hq,one_mul,mul_comm]
  exact hr₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Tangent
end
