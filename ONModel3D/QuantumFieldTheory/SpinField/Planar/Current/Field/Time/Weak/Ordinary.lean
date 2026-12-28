module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Weak.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Mark.Approx
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Uniform
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The zero-field one-leg time estimate on an enlarged dyadic block. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Qualification (amplitude amplitude_pos)
open NonGaussian.Bridge (response response_nonneg pairResponse pairResponse_nonneg)
open NonGaussian.Threshold (free_at_chi betaChi_pos)
open Scaling.Thermal.Length
open Twist.Row
open Twist.Row.Jump (tile mem_tile tile_card tile_size)
open scoped ENNReal

variable {t s : ℕ} {z : Site} {C K U ρ : ℝ}
open NonGaussian.Relative (block duration family incoming mass row)
open NonGaussian.Long.Range (dyadicWeight_le_weight)
open NonGaussian.Encounter (mem_cube)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ} {o : Site}

theorem enclose (ht : 1 ≤ t) (z : Site) :
    ∃ n : ℕ, t ≤ 2^n ∧ 2^n ≤ 12*t ∧
      ∃ o : Site, tile t z ⊆ block o n ∧ block o n ⊆ tile (2*t) z := by
  let j := Nat.log 2 (6*t)
  have hl : 2^j ≤ 6*t := Nat.pow_log_le_self _ (by omega)
  have hu : 6*t < 2^j * 2 := by
    rw [← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  have he : 2^(j+1) = (2:ℕ)^j * 2 := pow_succ ..
  refine ⟨j+1,by omega,by omega,fun a => z a - (↑(2^j:ℕ):ℤ),?_,?_⟩
  · intro i hi
    refine mem_cube.mpr fun a => ?_
    have hd := (Pressure.box_mem_iff _ _).mp (mem_tile.mp hi) a
    rw [Pi.sub_apply] at hd
    omega
  intro i hi
  refine mem_tile.mpr ((Pressure.box_mem_iff _ _).mpr fun a => ?_)
  have hd := mem_cube.mp hi a
  rw [Pi.sub_apply]
  omega

theorem duration_le (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ)
    (hC : 1 ≤ C) (ht : 1 ≤ t) (hl : t ≤ 2^n) (hu : 2^n ≤ 12*t)
    (hr : NonGaussian.Charge.Regular (amplitude ν) (-ρ) C t) :
    duration ν ρ n ≤ 1728 * C * (t:ℝ)^3 * amplitude ν t := by
  have he : NonGaussian.NearLeg.width ν ρ n ≤ C * amplitude ν t :=
    (dyadicWeight_le_weight _ _ _).trans (weight_after hν hρ hC ht hl hr)
  have hh : (2:ℝ)^n ≤ 12 * t := by exact_mod_cast hu
  exact (mul_le_mul (pow_le_pow_left₀ (by positivity) hh 3) he
    (NonGaussian.NearLeg.width_pos hν _ _).le (by positivity)).trans_eq (by ring)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
  {G : NonGaussian.Bridge.Graph I E} {q : I → ℝ} {P : Site → I}
  {D B : Finset Site} {g b : ℝ}

theorem external (h : Label.Diagonal.Local G q D P B K g b) (hz : block o n ⊆ B) (x : I) :
    (∑ i ∈ block o n, NonGaussian.Bridge.response G q x (P i)) ≤ 4 * K * ∑ i ∈ D, NonGaussian.Bridge.response G q x (P i) := by
  have he := Finset.sum_le_sum (s := D) fun i hi => h.external (h.inside hi) hz x
  rw [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at he
  apply le_of_mul_le_mul_left _ h.card_pos
  exact he.trans_eq (by ring)

/-- A single insertion on the intact chart, with the exterior
point retained as an arbitrary entrance label. -/
theorem block_price (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hr : ρ < 3) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
        {G : NonGaussian.Bridge.Graph I E} {q : I → ℝ} {P : Site → I} {o : Site},
      Retain.Weak.Interior ν (NonGaussian.Relative.Weak.State.ofGraph G q P) (block o n) δ →
      0 ≤ q → q ≤ 1 → Set.InjOn P (block o n) →
      (∀ i ∈ block o n, q (P i) = 1) → ∀ x : I,
      (∑ i ∈ block o n, ∑ j ∈ block o n, pairResponse G q x (P j) (P i)) ≤
        2 * C * duration ν ρ n * ∑ j ∈ block o n, NonGaussian.Bridge.response G q x (P j) := by
  obtain ⟨C,hC,hc⟩ := Retain.Weak.moments hν hρ hr 1
  refine ⟨C,hC,fun n => ?_⟩
  obtain ⟨δ,hδ,hm⟩ := hc n
  refine ⟨δ,hδ,?_⟩
  intro I E _ _ _ G q P o h hq hu hP hf x
  let loc := Function.invFunOn P ↑(block o n)
  have hl (i) (hi : i ∈ block o n) : loc (P i) = i := hP.leftInvOn_invFunOn hi
  obtain ⟨f,w,hw,he,hflow⟩ := Retain.Mark.flow G hq hu loc P (block o n) hl hf x
  let _ : ∀ t, IsFiniteMeasure (family G q x f t) := fun t =>
    NonGaussian.Bridge.Marked.law_finite _ _ _ hq
  have hh := hm hflow (Retain.Mark.interior_approx G he h) le_rfl (Finset.Subset.refl _)
  have hmass := Retain.Mark.mass_image G hq x he hP
  rw [Finset.sum_image hP] at hmass
  rw [hmass,pow_one] at hh
  rw [Finset.sum_comm]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))
  rw [NonGaussian.Relative.row,Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [NonGaussian.Relative.Clock.first,Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [hflow.first i hi j hj]
  have hp := Retain.Mark.pair_le G hu hw (he j hj) (show q (f i) = 1 by rw [he i hi,hf i hi])
  rw [he i hi] at hp
  exact hp.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak
