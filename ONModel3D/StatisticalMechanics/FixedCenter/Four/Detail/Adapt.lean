module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Detail.Physical
import Mathlib.Tactic

/-! The prediction at any first-sweep decision uses a subrecord of the
complete independent reading. Conditional Jensen transfers the centered
second moment without an assumption of translation invariance of the
subrecord. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Detail

open Filter MeasureTheory LeeYang PhaseDiagram Moderate
open Record (lattice readings reading outcomeLaw Outcome)
open Five.Harmonic (second continuous_second)
open scoped Topology

variable {N : ℕ+} {a b : Fin N} {β s h u α : ℝ} {k : ℕ}
local notation "V" => (Fintype.card (DyadicTorus k) : ℝ)

local notation "T" => DyadicTorus k
local notation "Λ" => Vertex (DyadicTorus k)

variable {p B : ℝ}
  {R : (DyadicTorus k → Bool) → (Vertex (DyadicTorus k) → Spin N) →
    Finset (Vertex (DyadicTorus k))}

theorem convex_sq_sub (m : ℝ) : ConvexOn ℝ Set.univ (fun t : ℝ => (t-m)^2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h := even_two.convexOn_pow (𝕜 := ℝ) |>.2 (Set.mem_univ (x-m)) (Set.mem_univ (y-m))
    ha hb hab
  simp only [smul_eq_mul] at h ⊢
  rwa [show a*x+b*y-m = a*(x-m)+b*(y-m) by linarith only [congrArg (· * m) hab]]

theorem subrecord (hab : a ≠ b) (w : Pressure.Window β a b k u s h)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hR : Reads a b R)
    {F : Spin N → ℝ} (hf : Continuous F)
    (hgain : gain (lattice β a b k s h) (outcomeLaw a b p) (reading hab s h) F ≤ V * B)
    (i : T) :
    let H := dyadicAction β a b k s h
    let m := mean H (fun σ => F (σ (.inl 0)))
    ∑ ω, coin p ω * mean H (fun τ =>
      (look hab H (fun σ => F (σ (.inl i))) (R ω τ) τ - m)^2) ≤ B := by
  intro H m
  have hm (x : T) : (∫ ω, F (ω x) ∂lattice β a b k s h) = m :=
    (Group.same_site hf x 0).trans (Record.integral_lattice (Record.continuous_site hf 0))
  have hv := Record.card_mul_gap (β := β) (k := k) hab w.plane w.sle w.hpos.le w.upper hp hp'
    (Record.continuous_site hf 0) m i
  simp only [Record.slide, zero_add] at hv
  simp only [gain, hm, ← hv] at hgain
  have hd := le_of_mul_le_mul_left hgain (Nat.cast_pos.mpr Fintype.card_pos)
  have hc : Continuous fun t : ℝ => (t - m)^2 := by fun_prop
  refine (Record.sum_coin_observed_le (β := β) (s := s) (h := h) hab
    (convex_sq_sub m) hc hp hp' (Record.continuous_site hf i) hR).trans ?_
  rw [Record.sum_coin_eq hab w.plane w.sle w.hpos.le w.upper hp hp'
    (Record.continuous_site hf i) hc]
  exact hd

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Detail
end
