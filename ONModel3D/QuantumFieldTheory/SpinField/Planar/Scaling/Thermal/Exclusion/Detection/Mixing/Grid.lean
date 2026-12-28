module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Portion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Square

/-! The uncentered mirror norm is decreasing beyond the support.
It suffices to test a fixed finite set of doubling distances before
passing back to all intermediate lattice planes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed.Construction.Displacement (InBox mirror_antitone)
open Stress.Fixed.Shell (mirror mirror_nonneg)
open Wall (Observable Pair rim vacuum)
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)

variable {X : Observable} {p : Pair} {r K h : ℕ} {α U : ℝ}

def distance (r k : ℕ) : ℕ := 2^k * (2*r)

def factor (k : ℕ) : ℝ := (2:ℝ)^k * 2

theorem factor_pos (k : ℕ) : 0 < factor k := by unfold factor; positivity

theorem cast_distance (r k : ℕ) : (distance r k : ℝ) = factor k * r := by
  unfold distance factor
  push_cast
  ring

theorem distance_le (r k : ℕ) : 2*r ≤ distance r k :=
  Nat.le_mul_of_pos_left _ (by positivity)

theorem bracket (hh : 2*r ≤ h) (hK : h ≤ distance r K) :
    ∃ k ≤ K, distance r k ≤ h ∧ h ≤ 2 * distance r k := by
  induction K with
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    simp only [distance,pow_zero,one_mul] at *
    omega
  | succ K ih =>
    by_cases he : h ≤ distance r K
    · obtain ⟨k,hk,hl,hu⟩ := ih he
      exact ⟨k,by omega,hl,hu⟩
    · refine ⟨K,by omega,(not_le.mp he).le,?_⟩
      simpa only [distance,pow_succ',mul_assoc] using hK

theorem to_grid (hK : h ≤ K*r) : h ≤ distance r K := by
  have h₁ : K ≤ 2^K := (Nat.lt_two_pow_self (n := K)).le
  exact hK.trans (Nat.mul_le_mul h₁ (by omega))

theorem inside (X : Observable) (hx : DependsOn X (box r : Set Site)) :
    InBox (XY.freeState betaChi) r X :=
  ⟨X.continuous.measurable,MemLp.of_bound X.continuous.aestronglyMeasurable ‖X‖
    (.of_forall X.norm_coe_le_norm),hx⟩

def Grid (X : Observable) (r K : ℕ) (α U : ℝ) : Prop :=
  ∀ W, Portion X r W → ∃ c ∈ Set.Icc (0:ℝ) 1, ∀ k ≤ K,
    (2 * factor k)^α *
      mirror (XY.freeState betaChi) (W - c • X) (distance r k) ≤ U

theorem Grid.uniform (hg : Grid p.X r K α U) (hr : 1 ≤ r) (hα : 0 ≤ α)
    (ha : neighborhood p.A ⊆ box r)
    (f : Observable) (hf : Test (rim p.A : Set Site) f) :
    ∃ c ∈ Set.Icc (0:ℝ) 1, ∀ h : ℕ, 2*r ≤ h → h ≤ K*r →
      (h:ℝ)^α * mirror (XY.freeState betaChi) (remainder p f c) h ≤ (r:ℝ)^α * U := by
  obtain ⟨c,hc,ht⟩ := hg _ (portion ha f hf)
  refine ⟨c,hc,?_⟩
  intro h hh hu
  obtain ⟨k,hk,hl,hi⟩ := bracket hh (to_grid hu)
  have h₁ : (h:ℝ) ≤ 2 * factor k * r := by
    rw [mul_assoc,← cast_distance]
    exact_mod_cast hi
  have h₂ := mirror_antitone free_at_chi (inside _ (remainder_depends ha f hf c))
    ((show r ≤ 2*r by omega).trans (distance_le r k)) hl
  refine (mul_le_mul (Real.rpow_le_rpow (by positivity) h₁ hα)
    h₂ (mirror_nonneg ..) (by have := factor_pos k; positivity)).trans ?_
  rw [Real.mul_rpow (by have := factor_pos k; positivity) (by positivity),
    remainder_mirror ha (by have := distance_le r k; omega) f hf c,
    mul_right_comm, mul_comm _ ((r:ℝ)^α)]
  exact mul_le_mul_of_nonneg_left (ht k hk) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
