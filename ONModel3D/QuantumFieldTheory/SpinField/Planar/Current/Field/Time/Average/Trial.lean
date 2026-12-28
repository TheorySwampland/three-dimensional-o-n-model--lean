module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average.Weight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use one set of trial moment bounds for the auxiliary row of
the exchange, the first field moment and the separated top moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average

open StatisticalMechanics.Susceptibility.Average
open NonGaussian.Relative.Weak (State)
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    {R : Rotor V E} {m n s l : ℕ} {D A : Finset Site} {P : Site → V}
    {C u t f U θ K a : ℝ} {y : Site}

def Trial (D A : Finset Site) (P : Site → V) (R : Rotor V E) (m : ℕ) (f M : ℝ) : Prop :=
  ∀ y ∈ A, ∀ k ≤ m, moment (Mark.fromSite R (P y)) P D k ≤ f * M^k

theorem Chart.row (h : Chart D A P R m n s C u t)
    (hm : 1 ≤ m) (hU : 1 ≤ U) (hf : 0 ≤ f) (hs : 4*C*f^2 ≤ u)
    (hx : ∀ z ∈ A, R.moment (P z) 1 ≤ f) (hq : Trial D A P R m f (U*t)) :
    Mark.Row R P D C u f (U*t) := by
  have hu := zero_le_one.trans hU
  have ht := h.tick.le
  have hc := zero_le_one.trans h.unit
  let J := State.ofGraph R.base 1 P
  have he (x : ↥D) : (∑ z : ↥D, J.pair x z) ≤ C * D.card * u := by
    rw [Finset.sum_coe_sort]
    exact h.upper x (h.subset x.property)
  refine ⟨h.nonempty,h.unit,h.density,hf,mul_nonneg hu ht,hs,fun z => hx z (h.subset z.property),
    ?_,he,?_,?_⟩
  · intro z
    rw [Finset.sum_coe_sort]
    exact h.lower z z.property
  · intro y
    have hy := hq y (h.subset y.property) 1 hm
    rw [moment_one,pow_one,← Finset.sum_coe_sort D] at hy
    exact hy
  · intro x y
    have hv := h.vacuum x (h.subset x.property) y y.property 1 hm
    rw [pow_one] at hv
    refine (Vacuum.one_le R P h.nonempty (mul_nonneg hc ht) x y (he x) hv).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left ht hU) hc)
      (add_nonneg (J.nonneg _) (mul_nonneg hc h.density.le))

theorem Chart.window (h : Chart D A P R m n s C u t)
    (hy : y ∈ A) (hs : s = n + (l+1)) (hU : 1 ≤ U) (hu : 1 ≤ θ * U)
    (hf : 0 ≤ f) (hf' : f^2 ≤ θ * u) (hq : Trial D A P R m f (U*t))
    (hc : Closed D P R (Located D P ((2^l:ℕ):ℝ) y) m θ (U*t)) :
    Window D P R m (2^l) y f θ (U*t) (cap C) u := by
  refine ⟨h.nonempty,h.density,hf,hf',hc,fun i hi => Piece.one (hq y hy i hi),
    fun z i hi => Piece.one (hq z (h.subset z.property) i hi),?_⟩
  exact ⟨_,h.weight_sum hy,fun z =>
    ⟨h.weight_ge y z,h.weight_far hy hs z,h.path_cost hy z hU hc.small hu⟩⟩

theorem first (h : Mark.Row R P D C u f (U*t)) (hs : 16*C * (f^2/u) ≤ θ/4) :
    moment (Trail.expectation R) P D 1 ≤ θ * (U*t/4) := by
  rw [moment_one,← Finset.sum_coe_sort D]
  refine (Mark.field_first R (zero_le_one.trans h.cost) h.density h.field h.small
    h.nonempty h.magnet h.lower h.site).trans ?_
  exact (mul_le_mul_of_nonneg_right hs h.price).trans_eq (by ring)

theorem Window.reduce (h : Window D P R m l y f θ (U*t) (cap C) u)
    (hm : 1 < m) (ho : Odd m) (hk : 0 ≤ K) (hc : 0 ≤ C)
    (hQ : siteCost m K (cap C) * θ ≤ a) (hH : fieldCost m K * (f^2/u) ≤ a * θ)
    (he : ∃ g : V → ℝ, 0 ≤ g ∧ (∑ z : ↥D, g (P z)) ≤ K * f * (U*t) ∧
      Turn D P R l m g f K u) :
    spaced (Mark.fromSite R (P y)) P D m l y ≤ a * f * (U*t)^m ∧
    spaced (Trail.expectation R) P D m l y ≤ a * θ * (U*t)^m := by
  obtain ⟨g,hg,hs,ht⟩ := he
  have hM := pow_nonneg h.closed.nonneg m
  exact ⟨(h.site hm ho hk (cap_pos _ hc).le hg hs ht).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQ h.field) hM),
    (h.field_time hm ho hk hg hs ht).trans (mul_le_mul_of_nonneg_right hH hM)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average
end
