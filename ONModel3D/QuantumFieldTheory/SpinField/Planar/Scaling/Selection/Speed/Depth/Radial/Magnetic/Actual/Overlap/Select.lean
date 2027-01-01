module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Setting
import Mathlib.Tactic.Positivity

/-! Select a small symmetric representative between two trials
and vary the common nonlinear term in this representative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap

open Filter Finset Reference MeasureTheory
open Meet (PositiveScale window)
open Meet.Reading (positive Hilbert)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays advance)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects average Route)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Adjacent ValidStep)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Relative (variation)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Update (Layers Invariant)
open Residual (slice after Rep)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A} {r : Route A (Word A m)}
    {μ : Schedule} {ν : ProbabilityMeasure Ω} {hc : Meet.Mixing.Interior K}
    {κ δ η ε : ℝ} {hκ : 0 < κ} {l : Filter ℕ} {y : ℕ → ℝ} {S : ℕ → ℕ}
    {p q : Time → Letters A} {hp : ∀ i, Lower (p i) κ} {hq : ∀ i, Lower (q i) κ}
    {hh : ∀ i, Homogeneous (q i)} {V : Time → Layers A} {N : ℕ} {D : Detector A X}
    {hN : D.sites ⊆ box N} {hs : ∀ s, N ≤ S s}

open Residual (scale_slice on_slice time_limit absorb_nat)
open Reverse (Cost)

variable {H : Time → Layers A} {F : ∀ s : Time, Reverse.Row A (S s.1)}
    {T : ∀ s : Time, Update.Power.Pair A (S s.1)} {k j n : ℕ} {B : ℝ}

open Actual.Stream
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)
open Residual (subinterval next_slice)

variable {U : Time → Layers A} {G : ∀ s : Time, Reverse.Row A (S s.1)}
    {Z : ∀ s : Time, Update.Power.Pair A (S s.1)}
    {b c d e : ℝ} {u v a M J t : ℕ}

open Update.Clip (order)

theorem choose (h : Setting ν δ hc β l y q S)
    (z : Trial hc β hκ l y hq hh S V G Z j) (g : Trial hc β hκ l y hq hh S H F T j)
    (e : Match l y hh S V H G F n k)
    (hn : 4 ≤ n) (J : ℕ) (hJ : 2 ≤ J) (hB : 0 < B) :
    ∃ d > (0:ℝ), ∃ b > (0:ℝ), ∃ u : ℕ, ∃ U : Time → Layers A,
    ∀ᶠ s in slice l y B, Choice β (hh s) J n d b u (y s.1) (V s) (H s) (U s) := by
  obtain ⟨d,hd,b,hb,u,he⟩ := (e.2 B hB).2 J hJ
  obtain ⟨_,_,hs'⟩ := g.small
  obtain ⟨c,hc',hg⟩ := (hs' B hB).field (2*J) (by omega)
  obtain ⟨_,_,hv'⟩ := z.small
  obtain ⟨a,ha,hv⟩ := (hv' B hB).field (2*J) (by omega)
  let P (s : Time) := Choice β (hh s) J n (min c d) b u (y s.1) (V s) (H s)
  refine ⟨min c d,lt_min hc' hd,b,hb,u,fun s => Classical.epsilon (P s),?_⟩
  have hy := scale_slice h.positive B
  filter_upwards [he,hg,hv,z.symmetric B hB,h.step le_rfl B hB,g.symmetric B hB,hy.pos,hy.zero.eventually_le_const one_pos,
    absorb_nat hy (show 1 < 4 by decide) 2] with s he hg hv h₂ hs hi hp' hu ht
  have h₁ := hs.2.1
  have h₃ : Decays (q s) (2*J) a (y s.1^7) (V s) := hv
  have hq' := positive (hq s) hκ
  have hh' : Decays (q s) (2*J) c (y s.1^7) (H s) := hg
  obtain ⟨U,hU,hs',hz⟩ := he.project h₁ h.respects hq' (by omega) hd hb (by
    rw [map_sub,Residual.fixed hq' (by omega) ha h₁ h.respects h₃ h₂,
      Residual.fixed hq' (by omega) hc' h₁ h.respects hh' hi])
  have h₄ := hU.mono le_rfl (min_le_right c d) le_rfl
  have h₅ := hh'.mono le_rfl (min_le_left c d) le_rfl
  refine Classical.epsilon_spec (p := P s) ⟨U,hs',h₄,h₅,?_,Residual.invariant_sum hi hs',hz,?_⟩
  · rw [two_mul,pow_one] at ht
    exact (Residual.sum_layers (by omega) h₅ h₄).mono le_rfl le_rfl
      ((add_le_add (pow_le_pow_of_le_one hp'.le hu (by decide : 4 ≤ 7))
        (pow_le_pow_of_le_one hp'.le hu hn)).trans ht)
  rw [Residual.summed_add (by omega) (lt_min hc' hd) h₅ h₄,sub_add_eq_sub_sub]
  exact hz

theorem adjust_terms (h : Setting ν δ hc β l y q S)
    (hr : Update.Ring.Physical ν η) (hδ : δ ≤ η)
    (e : Match l y hh S V H G F n k) (hn : 4 ≤ n)
    (hB : 0 < B)
    {k₁ : ℕ} (hk₁ : 2 ≤ k₁) (hM : 1 ≤ M)
    (hJ : demand j M (max k₁ k) ≤ 2*J)
    (g : Residual.Budget (I := Time) (A := A) (slice l y B) (fun s => y s.1) q (q ∘ after)
      (S := fun s => S s.1) (fun s => pair (S := S) H F s) 7 k₁)
    (hd : 0 < d)
    (hU : ∀ᶠ s in slice l y B, Choice β (hh s) J n d b u (y s.1) (V s) (H s) (U s)) :
    ∃ c > (0:ℝ), ∃ a : ℕ, ∀ᶠ s in slice l y B,
      Update.Power.Bound (q (after s)) (q s) (2*M) (order (orders j+1) (max k₁ k)) a c
        (y s.1^(n+3))
        (terms hc hκ hq S j s (full (S := S) H U G s) -
          terms hc hκ hq S j s (pair (S := S) H F s)) := by
  obtain ⟨a,ha⟩ := (e.2 _ (show 0 < B+1 by positivity)).1
  obtain ⟨a',hg⟩ := g.row
  let w := max k₁ k
  have hw := hk₁.trans (le_max_left k₁ k)
  obtain ⟨c,hc',C,hC,hv⟩ := Polynomial.nonlinear_difference hr m (orders j) (2*M)
    w (max a' a) (orders_pos j) (by omega) hw hd
  refine ⟨c,hc',max a' a+3*(orders j+1),?_⟩
  have hy := scale_slice h.positive B
  filter_upwards [(next_slice h.positive B).eventually ha,hg,hU,h.step hδ B hB,hy.pos,
    hy.zero.eventually_le_const one_pos,absorb_nat hy (by omega : n+3 < n+4) C]
    with s ha hg hU hstep hp' hu ht
  let v := pair (S := S) H F s
  let z := full (S := S) H U G s
  have h₀ : 0 < y s.1^n := pow_pos hp' n
  have h₁ : y s.1^n ≤ y s.1^4 := pow_le_pow_of_le_one hp'.le hu hn
  have h₂ : y s.1^7 ≤ y s.1^4 := pow_le_pow_of_le_one hp'.le hu (by decide)
  have h₃ : Update.Power.Bound (q s) (q (after s)) (demand j M w) w (max a' a) d (y s.1^4) v :=
    ⟨hU.polynomial.mono hJ le_rfl h₂,
      hg.mono (pow_pos hp' 7).le (le_max_left _ _) (le_max_left _ _) h₂⟩
  have h₄ : Update.Power.Bound (q s) (q (after s)) (demand j M w) w (max a' a) d (y s.1^n) (z-v) := by
    refine ⟨?_,ha.mono h₀.le (le_max_right _ _) (le_max_right _ _) le_rfl⟩
    change Decays _ _ _ _ (H s + U s - H s)
    rw [add_sub_cancel_left]
    exact hU.field.mono hJ le_rfl le_rfl
  have hb := hv hc (positive (hq s) hκ) (positive (hq (after s)) hκ)
    hstep.1 h₀ h₁ (pow_le_one₀ hp'.le hu) h₃ h₄
  refine hb.mono le_rfl le_rfl le_rfl le_rfl ?_
  rw [mul_assoc,mul_comm (y s.1^4),← pow_add]
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end
