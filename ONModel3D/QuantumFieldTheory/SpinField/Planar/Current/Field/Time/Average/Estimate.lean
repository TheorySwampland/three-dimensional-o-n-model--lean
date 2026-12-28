module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average.Cost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Combine the row estimates and the two exchange outputs. For the
site-to-field moment the ordinary pair is either averaged, or separated
from the start. The field-to-field moment carries two field factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average

open StatisticalMechanics.Susceptibility.Average Trail
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    {R : Rotor V E} {m l : ℕ} {D : Finset Site} {P : Site → V}
    {f θ M C K u : ℝ} {g : V → ℝ} {y : Site}

structure Window (D : Finset Site) (P : Site → V) (R : Rotor V E) (m l : ℕ)
    (y : Site) (f θ M C u : ℝ) : Prop where
  nonempty : D.Nonempty
  density : 0 < u
  field : 0 ≤ f
  small : f^2 ≤ θ * u
  closed : Closed D P R (Located D P l y) m θ M
  start : Open D P R (Located D P l y) m f M (P y)
  other : ∀ z : ↥D, Open D P R (Located D P l y) m f M (P z)
  price : ∃ W : ↥D → ℝ, (∑ z, W z) ≤ D.card * (C*u) ∧
    ∀ z : ↥D, u ≤ W z ∧ ((l:ℝ) ≤ dist z.val y → W z ≤ C*u) ∧
      ∀ i ≤ m, (∑ x : Fin i → ↥D, path R (P y) (P z) (marks P x)) ≤
        W z * saving θ i * M^i

def siteCost (m : ℕ) (K C : ℝ) := (m.factorial : ℝ) * charge m K * double m * C
def fieldCost (m : ℕ) (K : ℝ) := 2 * (m.factorial : ℝ) * charge m K * single m

theorem siteCost_pos (m : ℕ) (hk : 0 < K) (hc : 0 < C) : 0 < siteCost m K C := by
  have h := charge_pos m hk
  have h' := zero_lt_one.trans_le (double_ge m)
  unfold siteCost
  positivity

theorem fieldCost_pos (m : ℕ) (hk : 0 < K) : 0 < fieldCost m K := by
  have h := charge_pos m hk
  have h' := zero_lt_one.trans_le (single_ge m)
  unfold fieldCost
  positivity

theorem Window.pair (h : Window D P R m l y f θ M C u) (hm : 1 < m) :
    (∃ b : ↥D → ℝ, (∀ z : ↥D,
      Packed D P m (Row R (Located D P l y) [P y,P z]) (b z)) ∧
      ∑ z, b z ≤ D.card * (double m * θ * (C*u) * M^m)) ∧
    (∀ z, Apart D P l y z →
      Packed D P (m-1) (Row R (Located D P l y) [P y,z])
        (double m * θ * (C*u) * M^(m-1))) := by
  obtain ⟨W,hs,hw⟩ := h.price
  have ht := h.closed.small
  have hM := h.closed.nonneg
  have hd := zero_le_one.trans (double_ge m)
  have hp (z : ↥D) (k : ℕ) (hk : 0 < k) (hk' : k ≤ m) :=
    h.closed.double_cost h.field h.start (h.other z)
      (h.density.le.trans (hw z).1)
      (h.small.trans (mul_le_mul_of_nonneg_left (hw z).1 ht)) (hw z).2.2 hk hk'
  constructor
  · refine ⟨_,fun z => hp z m (by omega) le_rfl,?_⟩
    rw [← Finset.sum_mul,← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs
      (mul_nonneg hd ht)) (by positivity : 0 ≤ M^m)).trans_eq ?_
    ring
  · rintro z ⟨x,hx,rfl,he⟩
    refine (hp ⟨x,hx⟩ (m-1) (by omega) (by omega)).mono ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((hw ⟨x,hx⟩).2.1 he)
      (mul_nonneg hd ht)) (pow_nonneg hM _)

theorem Window.site (h : Window D P R m l y f θ M C u) (hm : 1 < m) (ho : Odd m)
    (hk : 0 ≤ K) (hc : 0 ≤ C) (hg : 0 ≤ g) (hs : (∑ i : ↥D, g (P i)) ≤ K * f * M)
    (he : Turn D P R l m g f K u) :
    spaced (Mark.fromSite R (P y)) P D m l y ≤ siteCost m K C * θ * f * M^m := by
  have ht := h.closed.small
  have hu := h.density
  have hd := zero_le_one.trans (double_ge m)
  have hb : 0 ≤ double m * θ * (C*u) := by positivity
  refine (he.site ho (Traded.sum (n := [P y]) (by omega) hg h.field hb h.closed.nonneg hk hu
    h.nonempty hs (h.pair hm).1 (h.pair hm).2)).trans_eq ?_
  rw [← mul_div_assoc,div_eq_iff hu.ne']
  unfold siteCost
  ring

theorem Window.field_time (h : Window D P R m l y f θ M C u) (hm : 1 < m) (ho : Odd m)
    (hk : 0 ≤ K) (hg : 0 ≤ g) (hs : (∑ i : ↥D, g (P i)) ≤ K * f * M)
    (he : Turn D P R l m g f K u) :
    spaced (expectation R) P D m l y ≤ fieldCost m K * (f^2/u) * M^m := by
  have hu := h.density
  have hb := mul_nonneg (zero_le_one.trans (single_ge m)) h.field
  refine (he.field ho (Traded.sum (n := []) (by omega) hg h.field hb h.closed.nonneg hk hu
    h.nonempty hs ?_ ?_)).trans_eq ?_
  · refine ⟨fun _ => single m * f * M^m,fun z =>
      h.closed.single_cost h.field (h.other z) le_rfl,?_⟩
    simp
  · rintro z ⟨x,hx,rfl,_⟩
    exact h.closed.single_cost h.field (h.other ⟨x,hx⟩) (by omega)
  · unfold fieldCost
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average
end
