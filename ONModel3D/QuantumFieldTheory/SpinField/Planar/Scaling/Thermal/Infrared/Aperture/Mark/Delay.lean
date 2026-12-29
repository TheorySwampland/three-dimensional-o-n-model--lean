module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Delay.Incident
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Excursion
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late.Balance
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late.Limit

/-! The sole remaining prefix estimate is an occupation bound.
First choose the cell scale, then the width of the prior tube, and
only then send the volume to infinity at each temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Delay

open Filter
open scoped Topology InnerProductSpace

open MeasureTheory NonGaussian Bridge Bridge.Chain
open StatisticalMechanics.PhaseDiagram
open Scaling.Record
open Contact (Annulus)
open scoped ENNReal Classical

variable (τ : Length.Band)
local notation "ν" => XY.freeState τ


open Current.Twist.Row.Aperture.Late (cancel parameters shrink)
open Contact (unit clock)
variable {V : Annulus} {i j l N : ℕ} {c D η ε r H : ℝ}

theorem estimate
    (hc : 0 < c) (hη : 0 < η) (hd : 0 < D) (he : 0 < ε)
    (hpara : 4 * (c^2 * D + 4*η) = c * ε)
    (hi : i ≤ j) (hN : (V.C+2)*2^j ≤ N)
    (hr : 0 ≤ r) (hr' : r ≤ 2^l) (hH : r < H)
    (ht : ENNReal.ofReal (Contact.unit ν j) * incident τ V N i j * ENNReal.ofReal (Contact.clock ν i) ≤
      ENNReal.ofReal (D * Contact.clock ν j))
    (hp : ENNReal.ofReal (Contact.unit ν j) * prior τ V l j N ≤
      ENNReal.ofReal (η * Contact.clock ν j * Contact.clock ν i))
    (hx : Excursion.mass τ V N j (2*2^i) H ≤
      ENNReal.ofReal (η * Contact.clock ν j * Contact.clock ν i)) :
    returns τ V N j r H ≤ ε * Contact.clock ν j := by
  have ha := Clock.clock_pos τ j
  apply (ENNReal.ofReal_le_ofReal_iff (mul_pos he ha).le).mp
  exact Current.Twist.Row.Aperture.Late.cancel hc hη hd ha (Clock.clock_pos τ i) hpara (returned τ V N j hr hH)
    (one_price τ _ r H hi hN) ht ((pair_split τ N V hi hr' H).trans (add_le_add hp hx))

variable {γ : ℕ → ℝ} {u : ℕ → ℕ}

def Prior (b : ℕ → Length.Band) (V : Annulus) (u : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ l : ℕ, ∀ᶠ n in atTop, ∀ᶠ N in atTop,
    ENNReal.ofReal (unit (XY.freeState (b n)) (u n)) * prior (b n) V (u n-l) (u n) N ≤
      ENNReal.ofReal (ε * clock (XY.freeState (b n)) (u n)^2)

theorem prior_scaled (h : Plateau γ u H) (ht : Prior (row h) V u)
    (k : ℕ) (he : 0 < ε) :
    ∃ l : ℕ, ∀ᶠ n in atTop, ∀ᶠ N in atTop,
      ENNReal.ofReal (unit (XY.freeState (γ n)) (u n)) * prior (row h n) V (u n-l) (u n) N ≤
        ENNReal.ofReal (ε * clock (XY.freeState (γ n)) (u n) *
          clock (XY.freeState (γ n)) (u n-k)) := by
  let B := (↑(2^k:ℕ):ℝ)^3
  have hd : 0 < B := by unfold B; positivity
  obtain ⟨t,ht'⟩ := ht _ (div_pos he hd)
  refine ⟨t,?_⟩
  filter_upwards [ht',h.large.eventually (eventually_ge_atTop k)] with n hn hk
  filter_upwards [hn] with N hN
  refine hN.trans (ENNReal.ofReal_le_ofReal ?_)
  have hf : 2^(u n) ≤ 2^k * (2:ℕ)^(u n-k) := by rw [← pow_add,Nat.add_sub_of_le hk]
  have hb := Clock.clock_ratio (row h n) (Nat.sub_le _ _) hf
  have ha := Clock.clock_pos (row h n) (u n)
  let g := clock (XY.freeState (γ n)) (u n)
  calc
    _ = ε * g * (g / B) := by change ε / B * g^2 = _; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀' hd).mpr hb) (mul_nonneg he.le ha.le)

theorem late (hb : Bounds) (h : Plateau γ u H) (hH : 0 < H)
    (hm : 20 ≤ V.a * 2^V.L) (ht : Prior (row h) V u) : Late (row h) V u := by
  obtain ⟨D,hD,L,hl⟩ := incident_bound hb hm
  intro m a v ε ha hv he
  obtain ⟨c,η,hc,hη,hs⟩ := parameters he hD
  obtain ⟨k,hk,hx⟩ := ((eventually_ge_atTop L).and
    (Excursion.small hb h hH V m hv hη)).exists
  obtain ⟨t,ht'⟩ := prior_scaled h ht k hη
  filter_upwards [shrink a one_pos t,shrink a hv m] with l h₁ h₂
  filter_upwards [hx,ht',h.large.eventually (eventually_ge_atTop (max l k)),
    h.short.eventually_le_const one_pos] with n hn hn' hu hw
  have hi : u n-k + L ≤ u n := by omega
  filter_upwards [hn,hn',hl (row h n) _ _ hi hw,eventually_ge_atTop ((V.C+2)*2^(u n))]
    with N hN hN' hN'' hR
  have hr := h₁ (u n) (by omega)
  rw [one_mul] at hr
  exact estimate (row h n) hc hη hD he hs (Nat.sub_le _ _) hR (by positivity)
    hr.le (h₂ (u n) (by omega)) hN'' hN' hN

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Delay
end
