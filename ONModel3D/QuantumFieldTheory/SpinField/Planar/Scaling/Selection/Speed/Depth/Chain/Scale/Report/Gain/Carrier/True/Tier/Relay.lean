module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Route
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Error
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A chain with exact copying can be replaced by a common chain of strictly
positive channels. The auxiliary row errors and the remaining excess of
the main letter share one budget. The final kernel is unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier

open Finset MeasureTheory StatisticalMechanics Reference
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open Recovery.Layer.Match
open UniqueCFT.Report (Law)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {B F Z : Type} [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype F] [Nonempty F] [Fintype Z] [Nonempty Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {δ d s : ℝ}

private theorem relay (ha : Allows δ d) (hd : 0 < d) (K : F → Law B) (U : Law B)
    (t : Trail Z) (H H' : F → Law Z) (K' : F → Law B)
    (hs : 0 < s) (hs' : s ≤ 1) (hK : ∀ w b, (K' w).mass b = (1+s)*(K w).mass b - s*U.mass b)
    (hH : ∀ w, 2*s + Draw.variation (H' w) (H w) ≤ d) :
    ∃ r : Route B (B × Z), (∀ w, ((K' w).pair (H' w)).bind r.kernel = K w) ∧
      ∀ {L : ℕ} (P : Sensor F 0 L), t.Ready P K H (δ/2) → r.Valid (pair P K' H') δ := by
  induction t generalizing s K' with
  | @last Z _ _ _ _ =>
    let T := copy U le_rfl hs
    let Q : B × Z → Law B := fun x => T x.1
    have he (w : F) : ((K' w).pair (H' w)).bind Q = K w := by
      rw [show Q = (fun x : B × Z => T x.1) from rfl,bind_first]
      ext b
      simpa using copy_bias (U := U) le_rfl hs (hK w) b
    refine ⟨.last Q,he,?_⟩
    intro L P h
    change Masks (pair P K H) (coarse P K) (δ/2) at h
    change Masks (pair P K' H') (coarse (pair P K' H') Q) δ
    have hc : coarse (pair P K' H') Q = coarse P K := by
      rw [pair,coarse_bind]
      exact congrArg (coarse P) (funext he)
    rw [hc]
    exact ha.masks (pair_distance P (fun w =>
      (add_le_add (bias_distance hs.le (hK w)) le_rfl).trans (hH w))) (same_distance _ hd.le) h
  | @next Z C _ _ _ _ _ _ _ _ J rest ih =>
    let V := aux H J (Classical.arbitrary F)
    let A := damp J V hs hs'
    have ht : 0 < s/2 := by positivity
    have hl : s/2 < s := by linarith only [hs]
    let T := copy U ht.le hl
    let K₁ := fun w => (K' w).bind T
    let H₁ := fun w => (H' w).bind A
    have hk (w : F) (b : B) : (K₁ w).mass b = (1+s/2)*(K w).mass b - s/2*U.mass b :=
      copy_bias ht.le hl (hK w) b
    have hh (w : F) : 2*(s/2) + Draw.variation (H₁ w) (aux H J w) ≤ d := by
      have h₁ : Draw.variation (H₁ w) (aux H J w) ≤ s + Draw.variation (H' w) (H w) :=
        damp_distance H H' J V hs hs' w
      linarith only [h₁,hH w]
    obtain ⟨r,hr,hr'⟩ := ih (aux H J) H₁ K₁ ht (hl.le.trans hs') hk hh
    let Q : B × Z → Law (B × C) := fun x => (T x.1).pair (A x.2)
    have he (w : F) : ((K' w).pair (H' w)).bind Q = (K₁ w).pair (H₁ w) :=
      bind_pair _ _ T A
    refine ⟨.next Q r,fun w => ?_,?_⟩
    · change ((K' w).pair (H' w)).bind (fun x => (Q x).bind r.kernel) = _
      rw [← Law.bind_assoc,he,hr]
    intro L P h
    change Masks (pair P K H) (pair P K (aux H J)) (δ/2) ∧ rest.Ready P K (aux H J) (δ/2) at h
    change Masks (pair P K' H') (coarse (pair P K' H') Q) δ ∧ r.Valid (coarse (pair P K' H') Q) δ
    have hc : coarse (pair P K' H') Q = pair P K₁ H₁ := by
      rw [pair,coarse_bind,pair]
      exact congrArg (coarse P) (funext he)
    rw [hc]
    exact ⟨ha.masks (pair_distance P (fun w =>
      (add_le_add (bias_distance hs.le (hK w)) le_rfl).trans (hH w))) (pair_distance P (fun w =>
      (add_le_add (bias_distance ht.le (hk w)) le_rfl).trans (hh w))) h.1,hr' P h.2⟩

variable [MeasurableSpace F] [MeasurableSingletonClass F]

/-- The same positive channels work for every input sensor and every cell width. -/
theorem Trail.route (t : Trail Z) (K : F → Law B) (H : F → Law Z) (hδ : 0 < δ) :
    ∃ r : Route B F, r.kernel = K ∧ ∀ {L : ℕ} (P : Sensor F 0 L), t.Start P K H (δ/2) → r.Valid P δ := by
  obtain ⟨d,hd,ha⟩ := allows hδ
  obtain ⟨a,ha',hm⟩ := kernel_floor K
  let s := min 1 (min (a/2) (d/2))
  have hs : 0 < s := lt_min one_pos (lt_min (by positivity) (by positivity))
  have h₁ : s ≤ 1 := min_le_left _ _
  have h₂ : s ≤ a/2 := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : s ≤ d/2 := (min_le_right _ _).trans (min_le_right _ _)
  let U := K (Classical.arbitrary F)
  let K' := fun w => tilt (K w) U hs.le fun b =>
    (h₂.trans_lt (by linarith only [ha'] : a/2 < a)).trans_le (hm w b)
  have hk (w : F) (b : B) : (K' w).mass b = (1+s)*(K w).mass b - s*U.mass b := rfl
  have hh (w : F) : 2*s + Draw.variation (H w) (H w) ≤ d := by
    simp only [Draw.variation,sub_self,abs_zero,sum_const_zero]
    linarith only [h₃]
  obtain ⟨r,hr,hv⟩ := relay ha hd K U t H H K' hs h₁ hk hh
  let Q := fun w => (K' w).pair (H w)
  refine ⟨.next Q r,funext hr,?_⟩
  intro L P h
  change Masks P (pair P K' H) δ ∧ r.Valid (pair P K' H) δ
  exact ⟨ha.masks (same_distance P hd.le) (pair_distance P (fun w =>
    (add_le_add (bias_distance hs.le (hk w)) le_rfl).trans (hh w))) h.1,hv P h.2⟩

theorem Trail.flight (t : Trail Z) (K : F → Law B) (H : F → Law Z) (hδ : 0 < δ) :
    ∃ n : ℕ, ∃ κ₀ > (0:ℝ), ∀ {L : ℕ} {ν : ProbabilityMeasure Ω} {p : Letters B}
      {P : Sensor F 0 L} {κ : ℝ}, κ ≤ κ₀ → Repeated L P.read → Floor P κ →
      t.Start P K H (δ/2) → Reported ν p (coarse P K) κ δ →
      Flight ν p (coarse P K) κ δ n P (fun w => (K w).mass) := by
  obtain ⟨r,he,hv⟩ := t.route K H hδ
  obtain ⟨κ₀,hκ₀,h⟩ := r.flight
  refine ⟨r.length,κ₀,hκ₀,?_⟩
  intro L ν p P κ hk hr hf hs hm
  have h₁ := h (ν := ν) (p := p) hk hr hf (hv P hs)
  rw [he] at h₁
  exact h₁ hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier
end
