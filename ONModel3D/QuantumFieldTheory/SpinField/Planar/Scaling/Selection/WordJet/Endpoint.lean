module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker
import Mathlib.Tactic.Linarith

/-! Read a stationary word from one sparse path, including its true
two-point calibrations. This links local observations of the history to
the stationary ring recovery without assuming a comparison of predicted
words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet

open Filter Finset PowerSeries Real
open Meet.Sparse

variable {ι : Type*} {l : Filter ι} {a F z : ι → ℝ} {H : ι → History}
    {u : ∀ s, Thread.Path (H s)} {t : ι → Table} {k b D : ℕ} {L B K c d : ℝ}

/-- The same sparse path input works for a stationary target, where
only its true mass is extracted. -/
theorem Thread.Reports.expansion (h : Thread.Reports l a H u k b) (ha : Meet.PositiveScale l a)
    (hm : ∀ᶠ s in l, ∑ x ∈ (H s).law.atoms, (H s).law.q x ≤ 1)
    (hc : ∀ R : ℕ, ∀ᶠ s in l,
      (H s).Accurate (a s ^ (1-1/4:ℝ)) (a s ^ R) (a s ^ R) (√(a s)))
    (hz : ∀ᶠ s in l, ∀ x ∈ (H s).law.atoms, coeff 0 ((u s).second x (H s).length) = 1) :
    Meet.Sparse.Expansion l a H u k b where
  length := h.length
  normalized := h.normalized.mono fun _ hs _ hx => (hs _ hx).1
  moments m p := by
    filter_upwards [h.source m p, ha.pos, ha.zero.eventually_le_const zero_lt_one] with s hs hp hu
    have he : (√(a s))⁻¹ ≤ (a s)⁻¹ :=
      (inv_le_inv₀ (sqrt_pos.mpr hp) hp).mpr
        (le_sqrt_of_sq_le (by rw [sq]; exact mul_le_of_le_one_right hp.le hu))
    intro y hy
    refine le_trans ?_ ((hs y hy).trans he)
    exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Thread.Chain.localSize_nonneg _ _ _ _)
        (Thread.Chain.localSize_le _ _ _ ((one_le_inv₀ hp).mpr hu) y) _) ((H s).law.right x hx)
  real := hc
  rows := h.estimates ha
  mass := hm
  stationary := hz

/-- All moment and variation hypotheses of the marker recovery follow
from separate scalar coefficient bounds and raw record observations. -/
theorem marker (ha : Meet.PositiveScale l a) (h : Meet.Sparse.Expansion l a H u k b)
    (hb : 1 ≤ B) (hk : 0 ≤ K)
    (hl : ∀ᶠ s in l, ((t s).legs.card : ℝ) ≤ L * Meet.window a s)
    (hr : ∀ᶠ s in l, Meet.Marker.Restored (t s) (z s) (Meet.depth a D s) B K c)
    (hs : ∀ᶠ s in l, Subword (t s).atoms (t s).q (t s).legs
      (fun x i => |coeff 0 ((t s).leg x i).f|) (2*B))
    (hi : ∀ j p, ∀ᶠ s in l, (t s).Individual (√(a s))⁻¹ j p (√(a s))⁻¹)
    (hd : 0 ≤ d) (hf : ∀ᶠ s in l, 0 ≤ F s ∧ 1 + F s ≤ exp (d * Meet.depth a D s))
    (ho : ∀ m, ∀ᶠ s in l, (t s).Observed (H s).law (evaluation (u s) m) m (F s)) :
    Meet.Marker.Word l a D t z L B K c := by
  have ht : ∀ᶠ s in l, (t s).Second (2*B) :=
    (hr.and hs).mono fun _ h₀ => h₀.1.second hb h₀.2
  have hw := (records h ha (by linarith only [hb] : 1 ≤ 2*B) hl ht hi hd hf ho).window ha
  exact ⟨hb, hk, hl, hr, hs, hw.moment, hw.variation⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet
