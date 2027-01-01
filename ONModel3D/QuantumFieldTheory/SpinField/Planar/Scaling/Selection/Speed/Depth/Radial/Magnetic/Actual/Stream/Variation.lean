module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream.Choice
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform nonlinear difference at one gain step. The number of
moments requested on the field may change after the dual order is
fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream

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

open Update.Clip (order)
open Actual.Polynomial (need)
open Update.Power (Pair)
open Residual (next_slice subinterval)

def demand (j M k : ℕ) := need (orders j) (2*M) k

theorem demand_le (j M k : ℕ) : 2*M ≤ demand j M k :=
  (le_max_left _ _).trans (le_max_left _ _)

def full (H U : Time → Layers A) (G : ∀ s : Time, Reverse.Row A (S s.1)) (s : Time) : Pair A (S s.1) :=
  (H s + U s,G (after s))

theorem vary (h : Data ν δ hc β r μ hκ l y hp hq hh V D hN hs)
    (hr : Update.Ring.Physical ν η) (hδ : δ ≤ η)
    (e : Match l y hh S V H (correction hκ hq p S) F n k) (hn : 4 ≤ n)
    (hB : 0 < B)
    {k₁ M J : ℕ} (hk₁ : 2 ≤ k₁) (hM : 1 ≤ M)
    (hJ : demand j M (max k₁ k) ≤ 2*J)
    (g : Residual.Budget (I := Time) (A := A) (slice l y B) (fun s => y s.1) q (q ∘ after)
      (S := fun s => S s.1) (fun s => pair (S := S) H F s) 7 k₁)
    {U : Time → Layers A} {d b : ℝ} {u : ℕ} (hd : 0 < d)
    (hU : ∀ᶠ s in slice l y B, Choice β (hh s) J n d b u (y s.1) (V s) (H s) (U s)) :
    ∃ c > (0:ℝ), ∃ a : ℕ, ∀ᶠ s in slice l y B,
      Update.Power.Bound (q (after s)) (q s) (2*M) (order (orders j+1) (max k₁ k)) a c
        (y s.1^(n+3))
        (terms hc hκ hq S j s (full (S := S) H U (correction hκ hq p S) s) -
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
  let z := full (S := S) H U (correction hκ hq p S) s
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Stream
end
