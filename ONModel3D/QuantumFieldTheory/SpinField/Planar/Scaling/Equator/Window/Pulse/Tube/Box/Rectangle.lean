module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube.Box.Law
public import UniqueCFT.Entropy.Pinned.Rectangle
public import UniqueCFT.Entropy.Partition.Average
import Mathlib.Tactic.Linarith

/-! A fixed rectangular test in a sampled frame. The box threshold
may depend on the frame and on the particular rectangle. Only the
prior record and the tested sites vary inside a fixed box. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube.Box

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition Filter Finset MeasureTheory
open scoped Topology

def Bound (U : ℕ → Finset Site) (R : ℕ → Finset Site → Finset Site → ℝ)
    (ω : Circle × ℂ) (C d₀ : ℝ) : Prop :=
  ∀ x y l t d : ℝ, 0 ≤ l → 0 ≤ t → 0 < max l t → 0 < d → d₀ ≤ d →
    ∀ᶠ n in atTop, ∀ {Z P Q : Finset Site}, Z ⊆ U n → P ⊆ U n \ Z → Q ⊆ U n \ Z →
      Disjoint P Q → (∀ i ∈ P, InRectangle x y l t (position ω i)) →
      (∀ i ∈ Q, Outside x y l t d (position ω i)) →
      info (R n) Z P Q ≤ C * (1 + max l t / d)

variable {S : Finset Site → ℝ} {U : ℕ → Finset Site}
  {R : ℕ → Finset Site → Finset Site → ℝ} {ω : Circle × ℂ}
  {C d₀ x y l t d : ℝ} {P Q K : Finset Site}

theorem Bound.square (a : Bound U R ω C d₀) (x y l d : ℝ)
    (hl : 0 < l) (hd : 0 < d) (hd₀ : d₀ ≤ d) :
    ∀ᶠ n in atTop, SquareAt (U n) (R n) (position ω) C x y l d := by
  filter_upwards [a x y l l d hl.le hl.le (hl.trans_le (le_max_left _ _)) hd hd₀] with n hn
  constructor
  intro Z P Q hz hp hq hdis hP hQ
  simpa only [max_self] using hn hz hp hq hdis hP hQ

theorem Bound.pair (a : Bound U R ω C d₀) (h : Box S U R)
    (hl : 0 ≤ l) (ht : 0 ≤ t) (hm : 0 < max l t) (hd : 0 < d) (hd₀ : d₀ ≤ d)
    (hpq : Disjoint P Q) (hp : ∀ i ∈ P, InRectangle x y l t (position ω i))
    (hq : ∀ i ∈ Q, Outside x y l t d (position ω i)) :
    cmi S P ∅ Q ≤ C * (1 + max l t / d) := by
  apply le_of_tendsto (h.tendsto_info P Q)
  filter_upwards [a x y l t d hl ht hm hd hd₀, h.grow.eventually_ge_atTop P,
    h.grow.eventually_ge_atTop Q] with n hn h₁ h₂
  exact hn (empty_subset _) (by simpa using h₁) (by simpa using h₂) hpq hp hq

/-- The entire finite complement can be used on the second side.
Purity eliminates it before taking the lattice limit. -/
theorem Bound.buffer (a : Bound U R ω C d₀) (h : Box S U R)
    (hl : 0 ≤ l) (ht : 0 ≤ t) (hm : 0 < max l t) (hd : 0 < d) (hd₀ : d₀ ≤ d)
    (hpk : P ⊆ K) (hp : ∀ i ∈ P, InRectangle x y l t (position ω i))
    (hq : ∀ i ∉ K, Outside x y l t d (position ω i)) :
    S P + S K - S (K \ P) ≤ C * (1 + max l t / d) := by
  apply le_of_tendsto (((h.read P).add (h.read K)).sub (h.read (K \ P)))
  filter_upwards [a x y l t d hl ht hm hd hd₀, h.grow.eventually_ge_atTop K, h.finite]
    with n hn hk hf
  rw [← outside_eq hf hpk hk]
  exact hn (empty_subset _) (by simpa using hpk.trans hk) (by simp)
    (disjoint_sdiff_self_right.mono_left hpk) hp (fun i hi => hq i (mem_sdiff.mp hi).2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube.Box
