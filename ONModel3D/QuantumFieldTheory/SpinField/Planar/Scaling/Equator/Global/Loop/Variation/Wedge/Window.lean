module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge.Allowance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge.Center
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two endpoint readings can be charged to the annulus added
when the window is enlarged. After a fixed number of enlargements
the budget on the largest window has a coefficient of one quarter. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge

open MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {M K C : ℝ} {m : ℕ} {w : ℝ → ℝ}

theorem Span.window (h : Span S w m C) (hs : StripEntropy S M)
    (hf : Inner.FlipInvariant S) (he : ExteriorDecay S)
    (hk : 0 ≤ K) (hh : Step.HalfBound S K) (hC : 0 ≤ C)
    (hw : ∀ r > (0:ℝ), budget S r ≤ w r) (hm : MonotoneOn w (Ioi 0))
    (hx : ∀ ε > (0:ℝ), ∃ D ≥ (0:ℝ), ∀ r > (0:ℝ), excess S r (8*r) ≤ D + ε*w r) :
    ∃ D ≥ (0:ℝ), ∃ N : ℕ, ∀ r > (0:ℝ), budget S r ≤ D + (1/4)*w (r*2^N) := by
  let B := 3+40000*C
  have hB : 0 ≤ B := by unfold B; positivity
  have hn (x : ℝ) (hx : 0 < x) : 0 ≤ w x := (budget_nonneg hs he hk hh x).trans (hw x hx)
  obtain ⟨N,ε,hε,hi⟩ := finite_iteration (mul_nonneg hB (by norm_num : (0:ℝ) ≤ 3))
    (allowance_pos m)
  obtain ⟨L,hL,hu⟩ := h.partial hs hf he hk hh hC hn hm hx ε hε
  obtain ⟨D,hD,hd⟩ := hi L hL
  let Z := (m+1)*N+1
  refine ⟨D,hD,Z,fun r hr => ?_⟩
  apply csSup_le (show ((fun x => x * Arm.Slot.Step.Jump.Flat.Erase.tail S x) '' Ioc 0 r).Nonempty
    from ⟨_,mem_image_of_mem _ ⟨hr,le_rfl⟩⟩)
  rintro _ ⟨x,hx,rfl⟩
  let V := w (r*2^Z)
  have hv : 0 ≤ V := hn _ (by positivity)
  have hW (u : ℝ) (hu : u ∈ Ioc 0 (x*2^Z)) : w u ≤ V :=
    hm hu.1 (show 0 < r*2^Z by positivity)
      (hu.2.trans (mul_le_mul_of_nonneg_right hx.2 (by positivity)))
  let f (n : ℕ) := centered S x ((m+1)*n)
  have hb (n : ℕ) (hn : n ≤ N) : f n ≤ ((n:ℝ)+1)*(allowance m*V) :=
    allowance_bound hs he hk hh hx.1 (fun u h => (hw u h.1).trans (hW u h)) hn
  have hs' (n : ℕ) (hn : n < N) :
      f n ≤ ((n:ℝ)+1)*(allowance m*(L+ε*V)) + B*3*(f (n+1)-f n) := by
    let k := (m+1)*n
    obtain ⟨h₁,h₂⟩ := cover hs he hx.1 k m
    have ha := allowance_step (S := S) (m := m) (C := B) hL hε hv hx.1 hW hu hn
    have hc : endpoint S m (x/2^(k+1)) (2*k+m+2) ≤ 3 * (f (n+1)-f n) := by
      unfold f
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact h₂
    rw [mul_assoc B]
    exact h₁.trans (ha.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc hB)))
  have hz := hd V hv f hb hs'
  unfold f at hz
  rw [Nat.mul_zero, center_zero] at hz
  exact (disk_le_price hs he hx.1).trans hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge
