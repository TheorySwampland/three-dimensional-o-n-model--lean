module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Square

/-! A signed local error that vanishes in one family of physical
mirror norms also vanishes on the full free wall. Use one extra
power in the transfer estimate. The proof works on arbitrary filters,
including an iterated limit over the width of a Ward shell. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic

open Filter MeasureTheory NonGaussian
open scoped Topology
open StatisticalMechanics.PhaseDiagram.XY (freeState)
open Stress.Fixed (Observable IsBoundedObservable prediction prediction_nonneg)
open Stress.Fixed.Shell (mirror mirror_nonneg transfers)
open Stress.Fixed.Construction.Displacement (inBox_bounded mirror_antitone)
open NonGaussian.Threshold (free_at_chi)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {X : ι → Observable} {p C : ℝ}

theorem detect (ht : Current.BoundedTwist) (hn : Tendsto N l atTop)
    (hp : 0 ≤ p) (hc : 0 < C)
    (hx : ∀ δ : ℝ, 0 < δ → δ < 1/2 → ∀ᶠ i in l,
      IsBoundedObservable (X i) ∧ DependsOn (X i) (box ⌊δ*N i⌋₊ : Set Site) ∧
      δ^p * prediction (X i) ⌊δ*N i⌋₊ ≤ C)
    (hm : ∀ δ : ℝ, 0 < δ → δ < 1/2 →
      Tendsto (fun i => mirror (freeState betaChi) (X i) ⌊δ*N i⌋₊) l (𝓝 0)) :
    Tendsto (fun i => prediction (X i) (N i)) l (𝓝 0) := by
  obtain ⟨D,hD,htr⟩ := transfers free_at_chi ht (show 0 ≤ p+1 by positivity)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let δ := min (1/4:ℝ) (ε/2/(D*C))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ < 1/2 := (min_le_left ..).trans_lt (by norm_num)
  have hsmall : D*(δ*C) ≤ ε/2 := by
    rw [← mul_assoc,mul_comm D,mul_assoc]
    exact (le_div_iff₀ (by positivity : 0 < D*C)).mp (min_le_right ..)
  have hg := (hm δ hδ hδ').const_mul D
  rw [mul_zero] at hg
  have hN := (tendsto_nat_floor_mul_atTop _ hδ).comp hn
  filter_upwards [hn.eventually (eventually_gt_atTop 0),hx δ hδ hδ',
    hN.eventually htr,hg.eventually_lt_const (half_pos he)] with i hi hu hv hw
  let n := N i
  let r := ⌊δ*N i⌋₊
  let Z := X i
  let a := mirror (freeState betaChi) Z r
  have ha : 0 ≤ a := mirror_nonneg ..
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hi
  have hr : (r:ℝ) ≤ δ*n := Nat.floor_le (by positivity)
  have hr' : 2*r ≤ n := by
    have hle : 2*(r:ℝ) ≤ n := by
      linarith only [hr,mul_le_mul_of_nonneg_right hδ'.le hn'.le]
    exact_mod_cast hle
  have h₁ := hv n hr' Z hu.1 hu.2.1 ((n:ℝ)^(p+1)*a)
    (by positivity) (fun s hs hs' => mul_le_mul
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hs') (by positivity))
      (mirror_antitone free_at_chi (inBox_bounded _ hu.1 hu.2.1) le_rfl (by change 2*r ≤ s at hs; omega))
      (mirror_nonneg ..) (by positivity))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (prediction_nonneg ..)]
  have h₂ : (r:ℝ)^(p+1)*prediction Z r ≤ (n:ℝ)^(p+1)*(δ*C) := by
    refine (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hr (by positivity : 0 ≤ p+1))
      (prediction_nonneg ..)).trans ?_
    rw [Real.mul_rpow hδ.le hn'.le,Real.rpow_add_one hδ.ne']
    exact (le_of_eq (by ring : δ^p*δ*(n:ℝ)^(p+1)*prediction Z r =
      (n:ℝ)^(p+1)*(δ*(δ^p*prediction Z r)))).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu.2.2 hδ.le) (by positivity))
  refine lt_of_mul_lt_mul_left ?_ (show 0 ≤ (n:ℝ)^(p+1) by positivity)
  refine h₁.trans_lt ((mul_le_mul_of_nonneg_left (add_le_add h₂ le_rfl) hD.le).trans_lt ?_)
  rw [← mul_add,mul_left_comm D, mul_add D]
  exact mul_lt_mul_of_pos_left ((add_lt_add_of_le_of_lt hsmall hw).trans_eq
    (add_halves ε)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic
