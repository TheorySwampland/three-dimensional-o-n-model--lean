module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Double.Physical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Double.Product
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Double.Read
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Double.Field

/-! Stop the two positive labels successively at the first entrance
to the same intact set. After a pointwise comparison in the common
remaining graph the four-point average rejoins exactly and the
dipole term rejoins into a single ordinary visit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact

open Filter NonGaussian.Bridge Thermal.Length.Arrival Thermal.Length.Weak
open Thermal.Ring.Patch (fixed)
open Chain.Signed (environment)
open scoped ENNReal

variable {V E α : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (g : NonGaussian.Bridge.Graph V E) (S H : Finset V) (x : V) (T : Finset α) (f : α → V)
  {K ε : ℝ}

theorem double (hS : S ⊆ H) (hx : x ∉ H) (hf : ∀ i ∈ T, f i ∈ H)
    (hK : 0 ≤ K) (he : 0 ≤ ε)
    (h : ∀ u v : V,
      u ∈ H → (∃ z : V, z ∉ H ∧ g.jump z u ≠ 0) →
      v ∈ H → (∃ z : V, z ∉ H ∧ g.jump z v ≠ 0) →
      ∀ q : V → ℝ, 0 ≤ q → q ≤ 1 → (∀ i ∈ H, q i = 1) →
        fixed (environment g q) u S * fixed (environment g q) v S ≤
          K * average g T f u v q + ε * response g q u v) :
    Pair.moment g S x ≤
      K * average g T f x x 1 + ε * (visit g 1 x x (· ∈ H)).toReal := by
  rw [Double.hard]
  apply le_of_tendsto (Split.limit g x S)
  filter_upwards [eventually_ge_atTop 0] with t ht
  have h₁ := mul_nonneg hK (average_nonneg g T f x x 1)
  have h₂ := mul_nonneg he (ENNReal.toReal_nonneg (a := visit g 1 x x (· ∈ H)))
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg h₁ h₂)).mp
  rw [Double.finite _ _ _ ht, ENNReal.ofReal_add h₁ h₂, ENNReal.ofReal_mul hK,
    ENNReal.ofReal_mul he, ENNReal.ofReal_toReal (visit_finite g zero_le_one),
    ← Double.rejoin g H T f K ε hf x x zero_le_one]
  let A := gate (· ∈ H)
  let G := ghost g S ht
  have hn : A none := trivial
  rw [← four_rejoin G zero_le_one hn hn]
  refine Double.physical H g S ht x zero_le_one hS hx _
    (Double.read g T f K ε x) (Double.measurable g T f K ε x) ?_
  intro u hu ha r hr hr' ho hi
  have hr₁ : 0 ≤ r ∘ some := fun i => hr (some i)
  rw [Exterior.comm G r none (some u) (some x), ← four_rejoin G hr hn hn,
    ← Double.terminal g H T f K ε hf x u hu hr₁]
  refine Double.physical H g S ht x hr hS hx _
    (Double.read g T f K ε u) (Double.measurable g T f K ε u) ?_
  intro v hv hb p hp hp' hp₀ hp₁
  have hh (i) (h' : i ∈ H) : p (some i) = 1 := (hp₁ i h').trans (hi i h')
  have hm := Double.product g S v u ht hp (hp₀.trans ho) (hh v hv) (hh u hu)
    (fun i h' => hh i (hS h'))
  have hw := h v u hv hb hu ha (p ∘ some) (fun i => hp (some i))
    (fun i => (hp' (some i)).trans (hr' (some i))) hh
  refine (ENNReal.ofReal_le_ofReal (hm.trans hw)).trans_eq ?_
  rw [ENNReal.ofReal_add (mul_nonneg hK (average_nonneg ..))
    (mul_nonneg he (response_nonneg ..)), ENNReal.ofReal_mul hK, ENNReal.ofReal_mul he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact
