module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Weak.Support
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Grid.Prices
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Column.Fold
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Scale.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The density of a dyadic block pays for every translated row and
for a pair with a fixed relative separation. In the reverse estimate
the starting site may be a corner of the block. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Vacuum

open MeasureTheory NonGaussian Relative Threshold
open Relative.Weak (State)
open Twist.Row
open Critical (pointDecayConstant)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {J : State} {o y z : Site} {A : Finset Site} {s l n : ℕ} {δ : ℝ}

theorem small_field (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {s N : ℕ}, s ≤ N →
      axial ν (2^N) ≤ C * boxDensity ν (2^s) := by
  refine ⟨max 1 pointDecayConstant,le_max_left ..,fun {i j} hij => ?_⟩
  exact ((axial_antitone hν (Nat.pow_le_pow_right (by decide : 0 < 2) hij)).trans
    (Bridge.Chain.Adaptive.axial_density hν i)).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (boxDensity_pos hν (by positivity)).le)

theorem block_density (ν : ProbabilityMeasure (SpinConfiguration 2)) (o : Site) (s : ℕ) :
    ((block o s).card : ℝ) * boxDensity ν (2^s) = boxSum ν (2^s) := by
  rw [block_card,boxDensity,Nat.cast_pow,Nat.cast_two,mul_div_cancel₀ _ (by positivity)]

theorem translated (hν : IsFreeBoundaryState betaChi ν) (o y : Site) (s : ℕ) :
    ∑ z ∈ block o s, twoPoint ν (y-z) ≤ ∑ u ∈ box (2^s), twoPoint ν (y-(o+u)) := by
  apply Finset.sum_le_sum_of_injOn (fun z => z-o) (fun _ _ _ _ h => sub_left_injective h)
  · intro v hv
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hv
    refine Fintype.mem_piFinset.mpr fun a => Finset.mem_Icc.mpr ?_
    have h := Encounter.mem_cube.mp hz a
    rw [Pi.sub_apply]
    omega
  · intro z _
    rw [add_sub_cancel]
  exact fun _ _ _ => twoPoint_nonneg hν _

theorem row_inside (hν : IsFreeBoundaryState betaChi ν)
    (h : Retain.Weak.Interior ν J A δ) (hb : block o s ⊆ A) (hy : y ∈ block o s) :
    ((block o s).card : ℝ) * boxDensity ν (2^s) ≤ 1024 * ∑ z ∈ block o s, J.pair y z := by
  have hp := Finset.sum_le_sum (s := block o s) fun z hz => h.lower y (hb hy) z (hb hz)
  rw [← Finset.sum_div] at hp
  rw [block_density]
  unfold block at hy hp ⊢
  linarith only [hp,row_lower hν hy]

theorem point_apart (hν : IsFreeBoundaryState betaChi ν)
    (h : Retain.Weak.Strong ν J A δ) (hd : δ ≤ boxDensity ν (2^s)) (hy : y ∈ A)
    (hz : z ∈ A) (hs : s = n + (l+1)) (hl : (2:ℝ)^l ≤ dist z y) :
    J.pair y z ≤ (pointDecayConstant * ((2:ℝ)^(n+1))^3 + 1) * boxDensity ν (2^s) := by
  have hr : ((2^s:ℕ):ℝ) ≤ ((2^(n+1):ℕ):ℝ) * ‖y-z‖ := by
    rw [dist_comm,dist_eq_norm] at hl
    rw [show s = n+1+l by omega,Nat.cast_pow,Nat.cast_pow,Nat.cast_two,pow_add]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  have hp := twoPoint_le_density hν (by positivity : 0 < (2:ℕ)^s)
    (by positivity : 0 < (2:ℕ)^(n+1)) hr
  rw [Nat.cast_pow,Nat.cast_two] at hp
  rw [add_mul,one_mul]
  exact (h.pair y hy z hz).trans (add_le_add hp hd)

theorem local_bounds (hν : IsFreeBoundaryState betaChi ν) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ →
      ∀ {J : State} {A : Finset Site} {o : Site} {s : ℕ}, s ≤ N →
        Retain.Weak.Interior ν J A δ → block o s ⊆ A → ∀ y ∈ A,
        (∑ z ∈ block o s, J.pair y z) ≤ C * ((block o s).card : ℝ) * boxDensity ν (2^s) ∧
        (y ∈ block o s → ((block o s).card : ℝ) * boxDensity ν (2^s) ≤
          C * (∑ z ∈ block o s, J.pair y z)) ∧
        ∀ l : ℕ, s = n + (l+1) → ∀ z ∈ block o s, (2:ℝ)^l ≤ dist z y →
          J.pair y z ≤ C * boxDensity ν (2^s) := by
  obtain ⟨H,_,hh⟩ := Dipole.magnetic_sum hν
  let C := max 1024 (max (H+1) (pointDecayConstant * ((2:ℝ)^(n+1))^3 + 1))
  have hc : 1024 ≤ C := le_max_left ..
  refine ⟨C,(by norm_num : (1:ℝ) ≤ 1024).trans hc,fun N => ?_⟩
  obtain ⟨δ₀,h₀,hδ⟩ := Retain.Weak.uniform N (fun i d => d ≤ boxDensity ν (2^i))
    (fun i => ⟨_,boxDensity_pos hν (by positivity),fun {_} _ hl => hl⟩)
  refine ⟨δ₀,h₀,?_⟩
  intro δ hd hd' J A o s hs h hb y hy
  have he := hδ hd hd' s hs
  have hu : 0 < boxDensity ν (2^s) := boxDensity_pos hν (by positivity)
  refine ⟨?_,fun hi => (row_inside hν h hb hi).trans
    (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun _ _ => J.nonneg _)),?_⟩
  · have hp := Finset.sum_le_sum (s := block o s) fun z hz => h.pair y hy z (hb hz)
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hp
    have ht := (translated hν o y s).trans (hh _ (by positivity) y o)
    have hv := add_le_add ht (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (block o s).card))
    rw [block_density,← add_one_mul] at hv
    rw [mul_assoc,block_density]
    exact (hp.trans hv).trans (mul_le_mul_of_nonneg_right
      ((le_max_left ..).trans (le_max_right ..)) (boxSum_pos hν _).le)
  intro l hl z hz hzy
  exact (point_apart hν h.toStrong he hy (hb hz) hl hzy).trans
    (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) hu.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Vacuum
