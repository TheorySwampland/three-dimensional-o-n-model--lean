module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Time
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Profile.Scope

/-! Boundedness of every one-chain time moment of a rescaled mark, for all large boxes at each long record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open Prediction (observedSites mem_observedSites region)
open Relative (points Pristine duration duration_pos duration_grow powers)
open Relative.Probe (frame lifted_points frame_lower)
open Long.Margin (bulk bulk_pos mag_upper ceiling ceiling_pos)
open Long.Profile (Selected Scope)
open Marks (dose powerTime ensemble)
open scoped Topology ENNReal
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η M M' : ℝ} {n L j : ℕ} {a ψ : Point 2 → ℝ}
  {F : Critical.Spacing → SpinConfiguration 2 → Field 2}

theorem pristine_one (hν : IsFreeBoundaryState betaChi ν) (o : Site) (i : ℕ) :
    ∀ᶠ Λ in atTop, (0:Site) ∈ Λ ∧ frame o i ⊆ Λ ∧ Pristine ν (1 : ↥Λ → ℝ) (observedSites Λ (frame o i)) := by
  obtain ⟨B,hB⟩ := Prediction.shrink hν
  filter_upwards [eventually_ge_atTop {(0:Site)},eventually_ge_atTop (region o (B*(16*2^i)))] with Λ h h'
  exact ⟨h (Finset.mem_singleton_self 0),frame_lower hν hB h' (by exact zero_le_one) fun _ _ => rfl⟩

/-- The smoothed time unit at a fixed enlargement is below a multiple of the mark unit. -/
theorem duration_le_on {P : ℕ → Prop} (hν : IsFreeBoundaryState betaChi ν)
    (hw : Scope ν η P) (_hη : 0 < η) (hη' : η < 1/8) :
    ∃ ρ C : ℝ, 0 ≤ ρ ∧ ρ < 3 ∧ 0 < C ∧ ∀ᶠ n in atTop, P n →
      ∀ j, duration ν ρ (n+j) ≤ ((2:ℝ)^j)^3 * (C * markUnit ν n) := by
  obtain ⟨ρ,C,hρ,hρ',hC,h⟩ := hw.bounds
  have h0 : 0 ≤ ρ := by linarith only [hρ,hη']
  refine ⟨ρ,C,h0,hρ',hC,?_⟩
  filter_upwards [h 0] with n hn hs j
  have hb := (hn hs 0 le_rfl).charged
  rw [Nat.sub_zero,Nat.cast_zero,mul_zero,Real.rpow_zero,mul_one] at hb
  have hg := duration_grow hν h0 n j
  rw [add_comm j n] at hg
  refine hg.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [duration,markUnit,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem duration_le (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (hW : VanishingFourth ν F) (hη : 0 < η) (hη' : η < 1/8) :
    ∃ ρ C : ℝ, 0 ≤ ρ ∧ ρ < 3 ∧ 0 < C ∧ ∀ᶠ n in atTop, Selected ν η n →
      ∀ j, duration ν ρ (n+j) ≤ ((2:ℝ)^j)^3 * (C * markUnit ν n) :=
  duration_le_on hν (Scope.of_vanishing hν hF hW hη hη') hη hη'

theorem mark_time_on {P : ℕ → Prop} (hν : IsFreeBoundaryState betaChi ν)
    (hw : Scope ν η P) (hη : 0 < η) (hη' : η < 1/8) (ha : Bump a M L) (hψ : Bump ψ M' L) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, P n → ∀ᶠ Λ in atTop,
      powerTime (freeGraph betaChi_pos.le Λ) (inside Λ (leg ν n a)) (inside Λ (mark ν n ψ)) 1 m ≤ C := by
  obtain ⟨j,hj⟩ : ∃ j : ℕ, L ≤ 2^j := ⟨L,Nat.lt_two_pow_self.le⟩
  obtain ⟨ρ,C₁,hρ,hρ',hC₁,h₁⟩ := duration_le_on hν hw hη hη'
  obtain ⟨C₂,hC₂,h₂⟩ := powers hν hρ hρ' 5 m
  obtain ⟨C₃,hC₃,h₃⟩ := bulk_le hν hη.le j
  have hM := ha.scale_nonneg
  have hM' := hψ.scale_nonneg
  have hc := ceiling_pos
  refine ⟨M^2 * (M'*(((2:ℝ)^j)^3*C₁))^m * (C₂*(ceiling*C₃)),by positivity,?_⟩
  filter_upwards [h₁,eventually_ge_atTop 3] with n hn h3 hs
  filter_upwards [pristine_one hν 0 (n+j)] with Λ ⟨h0,hf,hp⟩
  let D := observedSites Λ (frame 0 (n+j))
  have hu := legUnit_pos hν n
  have hU := markUnit_pos hν n
  have hτ := duration_pos hν ρ (n+j)
  have hcell (x : ↥Λ) := h₂ (T := D) (Y := D) (D := D) (o := Relative.Probe.base 0 (n+j)) (i := n+j)
    h0 (by exact zero_le_one) le_rfl hp (lifted_points hf) subset_rfl subset_rfl x
  have ht := time_window (g := freeGraph betaChi_pos.le Λ) (D := D) (c := M/legUnit ν n) (d := M'/markUnit ν n)
    (w := inside Λ (leg ν n a)) (V := inside Λ (mark ν n ψ)) (fun x => leg_nonneg hν ha x.val)
    (by positivity) (below_flat ha hj hu) (fun x => mark_nonneg hν hψ x.val) (by positivity)
    (below_flat hψ hj hU) hτ m hC₂.le hcell
  refine ht.trans ?_
  have hb := (mag_upper hν hf (q := (1 : ↥Λ → ℝ)) le_rfl).trans
    (mul_le_mul_of_nonneg_left (h₃ n h3 (hw.selected n hs)) hc.le)
  have hd : M'/markUnit ν n*duration ν ρ (n+j) ≤ M'*(((2:ℝ)^j)^3*C₁) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hU,mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hn hs j).trans_eq (by ring)) hM'
  calc _ ≤ (M/legUnit ν n)^2 * (M'*(((2:ℝ)^j)^3*C₁))^m * (C₂*(ceiling*(C₃*legUnit ν n^2))) := by
        have hz := mag_nonneg (freeGraph betaChi_pos.le Λ) 1 D
        gcongr
    _ = _ := by field_simp

theorem mark_time (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (hW : VanishingFourth ν F) (hη : 0 < η) (hη' : η < 1/8) (ha : Bump a M L) (hψ : Bump ψ M' L) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, Selected ν η n → ∀ᶠ Λ in atTop,
      powerTime (freeGraph betaChi_pos.le Λ) (inside Λ (leg ν n a)) (inside Λ (mark ν n ψ)) 1 m ≤ C :=
  mark_time_on hν (Scope.of_vanishing hν hF hW hη hη') hη hη' ha hψ m

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
end
