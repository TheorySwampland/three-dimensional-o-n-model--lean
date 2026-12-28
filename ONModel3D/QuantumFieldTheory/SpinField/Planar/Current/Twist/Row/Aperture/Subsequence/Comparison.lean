module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Critical

/-! The annulus and its endpoint margins are fixed before testing
the deficit. For a terminal scale with a positive deficit, pack
at the last admissible contraction and use monotonicity to cover
the missing scales up to that same terminal radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Subsequence

open Filter NonGaussian
open IntegerCharge.Growth.History (State)
open Scaling.Record.Contact
open Scaling.Record.Axis (volumeWeight weight_pos)

variable {ν : State} {V : Annulus} {B : ℕ} {p A K d ε : ℝ}
open NonGaussian.Threshold (betaChi_pos free_at_chi)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Scaling.Thermal.Length (Band)
open Scaling.Thermal.Length.Newton.Small (fixed)

/-- The same annulus works at every sufficiently large scale whose
own deficit exceeds the threshold. -/
theorem pointwise (hν : IsFreeBoundaryState betaChi ν)
    (hB : 10 ≤ B) (hK : 0 < K) (hh : TimeBound ν B K) (hε : 0 < ε) :
    ∃ (V : Annulus) (d : ℝ), 20 ≤ V.a * 2^V.L ∧ 0 < d ∧ Retain ν V B K ∧
      ∀ j ≥ V.L, ε ≤ Charge.gap ν (2^j) → ∀ᶠ N in atTop, d ≤ mass ν V j N := by
  rw [free_unique hν free_at_chi] at hh ⊢
  obtain ⟨V,d,_,ha,hd,h⟩ := fixed hε 0
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (((B:ℝ)+20) / V.a) one_lt_two
  have ht : (B:ℝ)+20 < V.a * 2^(V.L+k) :=
    ((div_lt_iff₀' ha).mp hk).trans_le (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ one_le_two (Nat.le_add_left ..)) ha.le)
  have hl : 20 ≤ V.a * 2^(V.L+k) := by linarith only [ht,Nat.cast_nonneg (α := ℝ) B]
  let W : Annulus := ⟨V.C,V.a,V.A,V.L+k,(by norm_num : (1:ℝ) ≤ 20).trans hl⟩
  have hs : (B:ℝ) < W.a * 2^W.L := (lt_add_of_pos_right _ (by norm_num : (0:ℝ) < 20)).trans ht
  let b : Band := ⟨betaChi,half_le_self betaChi_pos.le,le_rfl⟩
  refine ⟨W,d,hl,hd,retain free_at_chi hB hK.le hh hs,fun j hj hg => ?_⟩
  filter_upwards [h b j ((Nat.le_add_right V.L k).trans hj) hg] with N hn
  exact (le_div_iff₀ (sq_pos_of_pos (Scaling.Thermal.free_axial_pos betaChi_pos (2^j)))).mpr hn

theorem terminal (hν : IsFreeBoundaryState betaChi ν) (hd : 0 < d)
    (hs : Single ν V K) {j : ℕ} (hj : V.L ≤ j)
    (hc : ∃ᶠ N in atTop, d ≤ mass ν V j N) (i : ℕ) (hi : i ≤ j) :
    volumeWeight ν i ≤ ((2:ℝ)^V.L)^3 * (factor V K / d) * volumeWeight ν j := by
  let t := min i (j-V.L)
  have ht : t + V.L ≤ j := by unfold t; omega
  have hti : t ≤ i := min_le_left ..
  have hit : i-t ≤ V.L := by unfold t; omega
  obtain ⟨N,hn,hm⟩ := (hc.and_eventually (hs t j ht)).exists
  have hl := (hn.trans (cost_le ν j ⟨1,meeting_one V j⟩ (crossing_le V j))).trans
    (cost_le ν j (bounded_count N V.C V.a V.A j (2^t)) (meeting_le V.C V.a V.A j (2^t)))
  have hw : volumeWeight ν t ≤ factor V K / d * volumeWeight ν j := by
    rw [div_mul_eq_mul_div,le_div_iff₀' hd]
    exact (mul_le_mul_of_nonneg_right hl (weight_pos hν t).le).trans (cost_packing hν ht hm)
  have hx := weight_shift hν t (i-t)
  rw [Nat.add_sub_of_le hti] at hx
  rw [mul_assoc]
  exact hx.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ one_le_two hit) _)
    hw (weight_pos hν _).le (by positivity))

theorem comparison (hν : IsFreeBoundaryState betaChi ν)
    (hp : 1 < p) (hA : 0 < A) (hg : ∀ R, Charge.Regular (boxSum ν) p A R)
    (hB : 10 ≤ B) (hK : 0 < K) (hh : TimeBound ν B K) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ j : ℕ in atTop, ε ≤ Charge.gap ν (2^j) →
      ∀ i ≤ j, volumeWeight ν i ≤ M * volumeWeight ν j := by
  obtain ⟨V,d,hm,hd,hr,hc⟩ := pointwise hν hB hK hh hε
  obtain ⟨U,hU,ho⟩ := occupation hν hp hA hg hm
  have hs := single hν hm hK.le hU.le hr ho
  let M := ((2:ℝ)^V.L)^3 * (factor V (K * 21^3 * U) / d)
  refine ⟨max 1 M,zero_lt_one.trans_le (le_max_left ..),?_⟩
  filter_upwards [eventually_ge_atTop V.L] with j hj he i hi
  exact (terminal hν hd hs hj (hc j hj he).frequently i hi).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ M) (weight_pos hν _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Subsequence
