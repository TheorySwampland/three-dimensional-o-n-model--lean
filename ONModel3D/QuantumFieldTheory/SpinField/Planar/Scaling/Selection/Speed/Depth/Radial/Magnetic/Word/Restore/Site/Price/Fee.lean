module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Price.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Terminal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Spread the whole-word exponential allowance over the stationary legs. In the empty word the law alone gives the required bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Price

open Filter Asymptotics Finset PowerSeries Real WordJet
open Meet (PositiveScale window depth)
open Meet.Graph (Slot Growth Control Transfer magnetic)
open scoped Classical Topology

variable {ι : Type} {l : Filter ι} {a z g : ι → ℝ} {t : ι → Table}
    {B K L c H γ : ℝ} {D : ℕ}

structure Paid (t : Table) (z : ℝ) (J : ℕ) (B K c E : ℝ) : Prop where
  mass : ∑ x ∈ t.atoms, t.p x ≤ 1
  whole : ∑ x ∈ t.atoms, t.p x * t.target x^2 ≤ ((2*B)^t.legs.card * exp E)^2
  total : |t.prediction - z| ≤ (2*B*(1+K))^t.legs.card * exp (-c*J)

def fee (C E : ℝ) (n : ℕ) := C * exp (2*E/(n+1:ℝ))

theorem fee_ge {C E : ℝ} (hc : 0 ≤ C) (he : 0 ≤ E) (n : ℕ) :
    C ≤ fee C E n :=
  le_mul_of_one_le_right hc (Real.one_le_exp_iff.mpr (by positivity))

theorem fee_pow {C E : ℝ} {n : ℕ} (hc : 0 ≤ C) (he : 0 ≤ E) (hn : 0 < n) :
    C^n * exp E ≤ (fee C E n)^n := by
  rw [fee,mul_pow,← exp_natCast_mul]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (pow_nonneg hc _)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  linarith only [mul_le_mul_of_nonneg_right h he]

theorem Paid.second {v : Table} {Z E : ℝ} {J : ℕ}
    (h : Paid v Z J B K c E) (he : 0 ≤ E) (ha : v.actual.Second (2*B)) :
    v.Second (fee (2*B) E v.legs.card) := by
  have hb := zero_le_one.trans ha.one
  have hw := fee_ge hb he v.legs.card
  refine ⟨ha.one.trans hw,?_,?_⟩
  · intro S hS
    exact (ha.actual S hS).trans (pow_le_pow_left₀ (pow_nonneg hb _)
      (pow_le_pow_left₀ hb hw _) _)
  rcases v.legs.eq_empty_or_nonempty with hz | hz
  · simpa only [Table.target,hz,prod_empty,one_pow,mul_one,card_empty,pow_zero] using h.mass
  exact h.whole.trans (pow_le_pow_left₀ (by positivity) (fee_pow hb he (card_pos.mpr hz)) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Price
end
