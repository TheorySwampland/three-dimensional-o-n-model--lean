module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump

/-! Apply the one-sixth improvement to a whole periodic graph.
The field sites and the background are passed to the next test
unchanged, apart from the clocks already used by the prefix. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region

open Filter NonGaussian Threshold StatisticalMechanics PhaseDiagram
open PhaseDiagram.Threshold (Side Cube project)
open Scaling.Thermal Scaling.Thermal.Length
open Critical.Drop (axial)
open Critical (slidingConstant)
open Bridge (response response_mono)
open Weak (ghost level erase)
open Weak.Lower (portion)
open Weak.Choose (At width)
open Jump (tile tile_subset mem_tile)

variable {P : Side} {s t l L B : ℕ} {ξ H c K : ℝ}

def Labels (P : Side) (ξ H : ℝ) (s t l L B : ℕ) : Prop :=
  ∀ o : Cube P, ∀ S : Finset (Cube P), Disjoint S (ball (l*s) o) →
  ∀ q : Cube P → ℝ, Fresh (ball (l*s) o) q →
  ∀ h : ℝ, ∀ hh : 0 ≤ h, ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ f : ℝ,
    0 < f → f ≤ level betaChi s * Real.sqrt u →
    let Q := Source.table q u
    let W := ghost (graph P) S hh
    (∀ i ∈ ball (3*s) o, response W Q (some i) none ≤ f) →
    ∀ z ∈ box (2*s), ∀ y r, At W (erase*Q) none (Weak.target (position o) z (L*t)) (some y) r →
      Jump.observed (graph P) S hh (place o) Q s (Function.update r none (Q none)) ≤
        Jump.threshold betaChi (portion B) s t →
      Jump.TwoLabel W r (some ∘ place o) (some y) (tile t z) betaChi ξ H z s L t

theorem jump (ht : 1 ≤ t) (hL : 6 ≤ L) (hl : 4 ≤ l) (hl' : l < L)
    (hw : width L * t ≤ s) (hB : 6 ≤ B)
    (hC : 54 * slidingConstant * Weak.Lower.expense ≤ B) (hb : B*t ≤ s)
    (hi : Remote.Inner betaChi c t) (hc : 0 < c)
    (he : 12 * Critical.Drop.axial (XY.freeState betaChi) (L*t) ≤ c/2 * level betaChi t^2)
    (hH : 0 < H) (hK : 0 ≤ K) (hξ : 0 < ξ) (hu : ξ * (127:ℝ)^3 ≤ portion B/8)
    (hy : 2 * ((L:ℝ)+3)^2 * slidingConstant * X betaChi t ≤ portion B/8 * X betaChi s)
    (hP : 2*(4*s) < P.val)
    (hr : ∀ o : Cube P, ∀ q : Cube P → ℝ, q ≤ 1 → Jump.full (graph P) q (place o) betaChi s)
    (hlabels : Labels P ξ H s t l L B) (htest : Uniform P K l t) :
    Uniform P (Jump.ceiling (portion B) (Remote.factor c) ξ H K L s t) l s := by
  intro o S hS q hq a ha h hh u hv hv' f hf hf' hcap
  let Q := Source.table q u
  let W := ghost (graph P) S hh
  have hβ : betaChi ∈ Set.Ioc (0:ℝ) betaChi := ⟨betaChi_pos,le_rfl⟩
  have hq' : 0 ≤ Q := Source.table_nonneg hq.1 hv.le
  have hq₀ : Fresh (ball (4*s) o) (Q ∘ some) :=
    ⟨hq.1,hq.2.1,fun i h => hq.2.2 _ (ball_mono _ (Nat.mul_le_mul_right _ hl) h)⟩
  have hS' : Disjoint S (ball (4*s) o) := hS.mono_right (ball_mono _ (Nat.mul_le_mul_right _ hl))
  have hfull := hr o q hq.2.1
  have h₀ := (Nat.mul_le_mul_right t hB).trans hb
  have h₁ := (Jump.widths hw).1
  have h₂ : position o a ∉ box (3*s) := fun h =>
    ha (ball_mono o (Nat.mul_le_mul_right s (show 3 ≤ l by omega)) (mem_iff.mpr h))
  have hm (i : Site) (hx : i ∈ box (3*s)) :
      response W Q (some (place o i)) none ≤ f :=
    hcap _ (place_mem (by omega : 2*(3*s) < P.val) o hx)
  have hg : Jump.Tested (graph P) S hh (place o) (position o) Q betaChi
      (portion B) (Remote.factor c) ξ H K f s t L
      (Jump.observed (graph P) S hh (place o) Q s) (Jump.threshold betaChi (portion B) s t) := by
    intro z hz y r h₃ h₄
    refine ⟨traits hP hL h₁ ht hB hC ((Nat.le_mul_of_pos_right B ht).trans hb)
      hi hc he hz hq₀ hv hf.le hf' hm hfull h₃ h₄,
      hlabels o S hS q hq h hh u hv hv' f hf hf' hcap z hz y r h₃ h₄,
      htest.field ht hP hl' hL h₁ hz hS' hq₀ h₃,?_⟩
    intro i hi'
    have h₅ : Source.table (r ∘ some) (Q none) ≤ Q := by
      rw [← Jump.restore_table]
      exact (Jump.reset_nonneg hq' h₃.entered.nonnegative h₃.entered.decrease).2.1
    refine (response_mono _ h₅ _ _).trans (hcap _ ?_)
    exact mem_iff.mpr (tile_subset h₀ hz (mem_tile.mpr hi'))
  have heq : Weak.target (position o) 0 s = Source.physical (fun i => i ∈ ball s o) := by
    funext i
    cases i with
    | none => rfl
    | some i =>
      change (position o i - 0 ∈ box s) = _
      rw [sub_zero]
      exact propext mem_iff.symm
  rw [← heq]
  exact Jump.estimate (graph P) S hh (place o) (position o) a Q hβ ht hL hw hB hC hb
    (interior hB hP hq₀) (Remote.factor_pos hc) hH hK hξ hu hy hq' hv hv' hf hf' h₂
    (position_step (by omega : 2*(2*s+1) < P.val) o) hm hfull hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region
