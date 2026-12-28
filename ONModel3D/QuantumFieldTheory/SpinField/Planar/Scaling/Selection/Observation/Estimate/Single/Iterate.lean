module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Bounded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Clip

/-! Each clipping step consumes at most half the allowed prediction
error. The coefficients of the bounded terms add at the fixed outer
radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single

open Stress.Fixed
open Equator.Window.Ramp.Budget.Plan.Scale
open Thermal.Exclusion.Wall.Prediction (Pin)
open Recovery.Layer.Match (Colors)

def LocalBound (ν : State) (α N : ℝ) : Prop :=
  ∀ l R : ℕ, 1 ≤ l → l ≤ R → ∀ L : ℝ, 0 ≤ L → ∀ X : Fin 2 → Observable,
    Colors X → (∀ i, IsBoundedObservable (X i)) →
      (∀ i, DependsOn (X i) (box l : Set Site)) → (∀ i, prediction (X i) l ≤ L) →
        ∃ c, Fit ν α X l R c (N*L)

variable {ν : State} {α C H M N U L : ℝ} {b l R : ℕ} {X : Fin 2 → Observable}

private theorem allowance (hC : 0 < C) (hb : 1 ≤ b) (hL : 0 ≤ L)
    (h : 2*C*b*U*M ≤ N) : C*b * (U*(M*L) + N*((2*C*b)⁻¹*L)) ≤ N*L := by
  have he : C*b * (N*((2*C*b)⁻¹*L)) = N*L/2 := by
    have hb' : 0 < (b:ℝ) := Nat.cast_pos.mpr hb
    field_simp
  rw [mul_add,he]
  linarith only [mul_le_mul_of_nonneg_right h hL]

theorem iterate (a : Growth ν α C) (hH : 0 < H) (hp : Pin H)
    (hb : 16 ≤ b) (hM : 0 < M) (hs : Step b M C)
    (h₀ : C*b*H ≤ N) (h₁ : 2*C*b*U*M ≤ N)
    (hu : ContinuousBound ν α U) : LocalBound ν α N := by
  intro l R
  suffices ∀ n l : ℕ, R-l = n → 1 ≤ l → l ≤ R → ∀ L : ℝ, 0 ≤ L →
      ∀ X : Fin 2 → Observable, Colors X → (∀ i, IsBoundedObservable (X i)) →
      (∀ i, DependsOn (X i) (box l : Set Site)) → (∀ i, prediction (X i) l ≤ L) →
        ∃ c, Fit ν α X l R c (N*L) from this _ l rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l hn hl hR L hL X hx hf hd hz
    have hC := a.constant_pos
    have hl' : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
    rcases lt_or_ge R (b*l) with h|h
    · have hh : (R:ℝ)/l ≤ b := (div_le_iff₀ hl').mpr (by exact_mod_cast h.le)
      have he (i) : prediction (X i) R ≤ H*L :=
        (prediction_compare hH hp hl hR (hf i) (hd i)).trans
          (mul_le_mul_of_nonneg_left (hz i) hH.le)
      refine ⟨0,(fit_zero a hl hR (mul_nonneg hH.le hL) he).mono a.free hl
        (hl.trans hR) ?_⟩
      rw [← mul_assoc _ H]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hC.le) hH.le).trans h₀) hL

    have hlb : l < b*l := by
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (by omega : 1 < b) hl
    obtain ⟨Y,hy,hyb,hey⟩ := hs l hl L hL X hx hf hd hz
    have hfy (i) : IsBoundedObservable (Y i) := .of_continuous (hy.continuous i)
    have hs' (i) : DependsOn ((X-Y) i) (box (b*l) : Set Site) :=
      fun _ _ e => congrArg₂ (· - ·)
        ((hd i).mono (Finset.coe_subset.mpr (Critical.Cut.box_subset hlb.le)) e)
        (hy.support i e)
    obtain ⟨c,hc⟩ := hu _ _ (hl.trans hlb.le) h _ (mul_nonneg hM.le hL) _ hy hyb
    obtain ⟨d,hg⟩ := ih _ (by omega : R-b*l < n) (b*l) rfl (hl.trans hlb.le) h _
      (by positivity) _ (sub_colors hx hy.toColors) (fun i => (hf i).sub (hfy i)) hs' hey
    refine ⟨c+d,((hc.combine hg a.free hf hfy).inward a hl hlb.le (hl.trans hR)).mono
      a.free hl (hl.trans hR) ?_⟩
    rw [Nat.cast_mul,mul_div_cancel_right₀ _ hl'.ne']
    exact allowance hC (by omega) hL h₁

theorem local_bound (a : Growth ν α C) (ht : Current.BoundedTwist)
    (hH : 0 < H) (hp : Pin H) (hu : ContinuousBound ν α U) :
    ∃ N : ℝ, 0 < N ∧ LocalBound ν α N := by
  obtain ⟨b,hb,M,hM,hs⟩ := step ht a.constant_pos
  have hC := a.constant_pos
  have hb' : 0 < (b:ℝ) := Nat.cast_pos.mpr (by omega)
  exact ⟨max (C*b*H) (2*C*b*U*M),by positivity,
    iterate a hH hp hb hM hs (le_max_left ..) (le_max_right ..) hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single
end
