module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube.Upper
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Line.Rectangle
public import UniqueCFT.Entropy.Strip.Lower.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Transfer actual finite readings on strictly interior rectangles.
The scalar envelope used in the lattice argument is capped strictly
above the target rate, so it remains a real number even if the
uncapped supremum of all finite readings were infinite. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Filter Set
open scoped Topology

/-- Q is indexed by gap, depth, length, and the finite reading.
The exponent is common to the gaps, while the prefactor may vary. -/
structure Magnetic (Q : ℝ → ℝ → ℝ → ℝ → Prop) (Z : ℝ → ℝ) (ρ : ℝ) : Prop where
  continuous : ContinuousAt Z 2
  power : ρ < 1
  sample : ∀ w : ℝ, 0 < w → (Z w : EReal) ≤ limsup (Line.rate (Q w)) atTop
  copies : ∀ w : ℝ, 0 < w → ∃ C : ℝ, Line.Copies (Q w) C ρ

def Lower (S : Finset Site → ℝ) (Q : ℝ → ℝ → ℝ → ℝ → Prop) (N : ℕ → ℝ) : Prop :=
  ∀ D W ε : ℝ, 0 < D → 0 < W → 0 < ε → ∀ v : ℝ, Q (2 + 2 * ε) D W v →
    ∀ y < v, ∀ᶠ n in atTop, y <
      stripMI S (N n * (D + 2 * ε)) (N n * (W + 2 * ε)) (N n * 2)

variable {S : Finset Site → ℝ} {Q : ℝ → ℝ → ℝ → ℝ → Prop} {Z : ℝ → ℝ}
  {N : ℕ → ℝ} {b C d ρ : ℝ}

private def scores (Q : ℝ → ℝ → ℝ → ℝ → Prop) (Z : ℝ → ℝ) (D W w : ℝ) : Set ℝ :=
  {x | x = 0 ∨ ∃ v, Q w D W v ∧ x = min v ((Z w + 1) * W)}

private def best (Q : ℝ → ℝ → ℝ → ℝ → Prop) (Z : ℝ → ℝ) (D W w : ℝ) : ℝ :=
  sSup (scores Q Z D W w)

private theorem bounded (D W w : ℝ) : BddAbove (scores Q Z D W w) := by
  refine ⟨max 0 ((Z w + 1) * W), ?_⟩
  rintro x (rfl | ⟨v, _, rfl⟩)
  · exact le_max_left _ _
  · exact (min_le_right _ _).trans (le_max_right _ _)

private theorem approximation (a : Magnetic Q Z ρ) : RectangleApproximation (best Q Z) Z := by
  intro w hw y hy
  by_cases h : y < 0
  · refine ⟨1, one_pos, Eventually.frequently ?_⟩
    filter_upwards [eventually_gt_atTop 0] with W hW
    exact h.trans_le (div_nonneg
      (le_csSup (bounded 1 W w) (show 0 ∈ scores Q Z 1 W w from Or.inl rfl)) hW.le)
  let β := (Z w - y) / 8
  have hβ : 0 < β := by unfold β; exact div_pos (sub_pos.mpr hy) (by norm_num)
  obtain ⟨C, hc⟩ := a.copies w hw
  obtain ⟨D, hD, hd⟩ := Line.rectangle ((le_of_not_gt h).trans hy.le)
    (a.sample w hw) hc a.power hβ
  refine ⟨D, zero_lt_one.trans_le hD, Eventually.frequently ?_⟩
  filter_upwards [hd, eventually_gt_atTop 0] with W hv hW
  obtain ⟨v, hq, hv⟩ := hv
  have hl : y < Z w - 4 * β := by unfold β; linarith only [hy]
  have hm := lt_min ((mul_lt_mul_of_pos_right hl hW).trans_le hv)
    (mul_lt_mul_of_pos_right (hy.trans (lt_add_one _)) hW)
  exact (lt_div_iff₀ hW).mpr (hm.trans_le (le_csSup (bounded D W w)
    (show min v ((Z w + 1) * W) ∈ scores Q Z D W w from Or.inr ⟨v, hq, rfl⟩)))

private theorem inner (hl : Lower S Q N) (hs : StripEntropy S b) :
    RectangleLower S (best Q Z) N (fun _ => 2) 2 := by
  intro D W ε hD hW hε y hy
  obtain ⟨x, hx, hxy⟩ := exists_lt_of_lt_csSup
    (show (scores Q Z D W (2 + 2 * ε)).Nonempty from ⟨0, Or.inl rfl⟩) hy
  rcases hx with rfl | ⟨v, hv, rfl⟩
  · exact Eventually.of_forall fun n => hxy.trans_le (hs.stripMI_nonneg _ _ _)
  · exact hl D W ε hD hW hε v hv y (hxy.trans_le (min_le_left _ _))

/-- At the single gap two, no uniformity in the rectangle sizes
or in the rate of convergence along the realization is required. -/
theorem Magnetic.limit (a : Magnetic Q Z ρ) (hs : StripEntropy S b)
    (he : BufferedExterior S C d) (hp : SeparatedStrips S C d)
    (hc : StripPartition S C d) (hm : ExteriorMonotone S) (hC : 0 ≤ C)
    (hN : Tendsto N atTop atTop) (hl : Lower S Q N) (hu : Upper S Z N) :
    Tendsto (fun n => N n * stripGap S (2 * N n)) atTop (𝓝 (Z 2)) := by
  refine tendsto_order.mpr ⟨fun y hy => ?_, fun _ hy =>
    hu.eventually hs he hp hc hC hN a.continuous hy⟩
  have hw := hs.eventually_stripGap_lower hm he hN (tendsto_const_nhds (x := 2))
    two_pos a.continuous (approximation a) (inner hl hs) hy
  filter_upwards [hw] with n hn
  rw [mul_comm (2 : ℝ)]
  exact hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube
end
