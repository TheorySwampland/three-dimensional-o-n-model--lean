module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh.Moment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform high moments for the enlarged cubes. The additional
dyadic levels depend only on the protection radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit

open MeasureTheory StatisticalMechanics Finset
open NonGaussian (betaChi twoPoint)
open NonGaussian.Threshold (betaChi_pos twoPoint_nonneg)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Encounter (cube mem_cube cube_card)
open NonGaussian.Relative (clock)
open Ramp (Gap ball)
open Ramp.Budget.Geometry (belt core corner)
open Record.Contact (around_mem)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {L d i R m : ℕ}
    {c z : Site} {D : Finset Site}

theorem enlarged (hd : L+1 ≤ 2^d) (i : ℕ) (z : Site) :
    ∃ o, region L (2^i) z ⊆ cube o (3*2^(i+d)) := by
  have hs : L*2^i < 2^(i+d) := by
    rw [add_comm,pow_add]
    exact Nat.mul_lt_mul_of_pos_right hd (by positivity)
  refine ⟨fun j => corner (2^i) z j - ↑(L*2^i : ℕ),fun x hx => mem_cube.mpr fun j => ?_⟩
  rw [region,around_mem,← Critical.mem_box_norm,PhaseDiagram.Pressure.box_mem_iff] at hx
  have h := hx j
  rw [Pi.sub_apply] at h
  omega

theorem room (g : Gap c R D) (hd : L+1 ≤ 2^d)
    (hr : 16*(2:ℝ)^(i+d) ≤ g.width*R) :
    16*((L:ℝ)+1)*↑(2^i : ℕ) ≤ g.width*R := by
  refine le_trans ?_ hr
  rw [Nat.cast_pow,Nat.cast_two,add_comm i,pow_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by exact_mod_cast hd) (by norm_num)) (by positivity)

theorem ambient (g : Gap c R D) (hr : 16*(2:ℝ)^i ≤ g.width*R) : 8*2^i ≤ R := by
  have hw : g.width * R ≤ (R:ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg _)
    (by unfold Gap.width; linarith only [g.one,g.two])
  exact_mod_cast (show 8*(2:ℝ)^i ≤ R by linarith only [hr,hw,show 0 < (2:ℝ)^i by positivity])

theorem expand_unit (hν : IsFreeBoundaryState betaChi ν) (i d : ℕ) :
    Mesh.unit ν (2^(i+d)) ≤ ((2:ℝ)^d)^3 * Mesh.unit ν (2^i) := by
  unfold Mesh.unit
  refine (mul_le_mul_of_nonneg_left (NonGaussian.Qualification.amplitude_antitone hν
    (show (2:ℕ)^i ≤ 2^(i+d) from pow_le_pow_right₀ one_le_two (by omega))) (by positivity)).trans_eq ?_
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_two,pow_add]
  ring

theorem local_moment (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hd : L+1 ≤ 2^d) (hm : Odd m) (hm' : 24 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {i R : ℕ} {Λ D : Finset Site} {c : Site}
      (g : Gap c R D) (a b : ↥Λ) (f : Site → ↥Λ), (∀ x ∈ belt g, (f x).val = x) →
      16 * (2:ℝ)^(i+d) ≤ g.width * R →
      a.val ∈ ball c R g.low → b.val ∉ ball c R g.high → b.val ∈ move c (box (2*R)) →
      ∀ z ∈ centers g (2^i),
      (clock f).power (NonGaussian.Bridge.Occupation.law (freeGraph betaChi_pos.le Λ) a b)
        (region L (2^i) z) m ≤
        C * ((R:ℝ)/2^i)^3 * twoPoint ν (b.val-a.val) * Mesh.unit ν (2^i)^m := by
  obtain ⟨C,hC,h⟩ := Mesh.moment hν ht hm hm'
  let B := (27:ℝ)^(1/24:ℝ) * ((2:ℝ)^d)^3
  have hB : 0 < B := by unfold B; positivity
  refine ⟨C * B^m,by positivity,?_⟩
  intro i R Λ D c g a b f hf hr ha hb hy z hz
  obtain ⟨he,he'⟩ := Mesh.ends g ha hb hy
  have hs := inside g (one_le_pow₀ one_le_two) (room g hd hr) hz
  obtain ⟨o,ho⟩ := enlarged hd i z
  have hw : 2 * (2:ℝ)^(i+d) ≤ g.width*R/8 := by linarith only [hr]
  refine (h (i := i+d) a b f (fun x hx => hf x (hs hx)) ho le_rfl (ambient g hr)
    he (hw.trans he') ?_).trans ?_
  · intro y hy'
    have hh := Mesh.near_end g ha hb (J := ∅) (w := 0) (z := y)
      (mem_filter.mpr ⟨hs hy',by simp⟩)
    exact ⟨hw.trans hh.1,hw.trans hh.2⟩
  let S := region L (2^i) z
  let q := (S.card:ℝ) / ((2:ℝ)^(i+d))^3
  have hq : q ≤ 27 := by
    have hh := (card_le_card ho).trans_eq (cube_card ..)
    apply (div_le_iff₀ (by positivity)).mpr
    refine (Nat.cast_le.mpr hh).trans_eq ?_
    push_cast
    ring
  have hq' : 0 ≤ q := by unfold q; positivity
  have hu := Mesh.unit_pos hν (s := 2^(i+d)) (one_le_pow₀ one_le_two)
  have hu' := Mesh.unit_pos hν (s := 2^i) (one_le_pow₀ one_le_two)
  have hg := twoPoint_nonneg hν (b.val-a.val)
  have h₁ : q^(1/24:ℝ) * Mesh.unit ν (2^(i+d)) ≤ B * Mesh.unit ν (2^i) := by
    unfold B
    rw [mul_assoc]
    exact mul_le_mul (Real.rpow_le_rpow hq' hq (by norm_num))
      (expand_unit hν _ _) hu.le (by positivity)
  have h₂ : (R:ℝ)/2^(i+d) ≤ (R:ℝ)/2^i :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ one_le_two (by omega))
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h₂ 3) hC.le) hg) (pow_le_pow_left₀ (by positivity) h₁ m)
    (by positivity) (by positivity)).trans_eq ?_
  rw [mul_pow]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit
