module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose the aperture and the crossing experiment simultaneously.
This retains the actual common sites when applying the thermal
two-arm estimate to a packing count. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture

open Filter
open scoped Topology InnerProductSpace

open StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Thermal.Length
open Newton.Contact (Roots)
open Scaling.Record.Contact (Annulus crossing mean)
open scoped ENNReal

variable {D K c A d : ℝ} {L : ℕ} {V : Annulus} {β : ℝ} {i j : ℕ}


def Crossing (D : ℝ) (V : Annulus) (d : ℝ) : Prop :=
  ∀ b : Band, ∀ j ≥ V.L, (2:ℝ)^j * m b ≤ D → ∀ᶠ N in atTop,
    d * g b j ^ 2 ≤ mean (in_band b.property).1.le j (crossing V j (N := N))

theorem margins (ht : Current.BoundedTwist) (hd : Density D c) (hc : 0 < c)
    (hL : 4 ≤ L) (hK : 0 ≤ K) (hr : Roots D K L) :
    ∃ (V : Annulus) (d : ℝ) (h : Meeting D),
      20 ≤ V.a * 2^V.L ∧ 0 < d ∧ Crossing D V d ∧ h.a = V.a ∧ h.A = V.A := by
  obtain ⟨V,w,ha,hw,hs⟩ := Newton.Contact.uniform ht hd hc hL hK hr
  obtain ⟨B,⟨j,U,hU,hu⟩,hB⟩ := ((Split.full ht hd hc hL hK hr V.a V.A ha).and_eventually
    (eventually_ge_atTop (L+8))).exists
  have hB' : 1 ≤ B := by omega
  obtain ⟨z,hz,hi⟩ := hd.interior_at hc hB'
  obtain ⟨p,hp⟩ := pow_unbounded_of_one_lt
    ((1 + 33 * (↑(4*B : ℕ) : ℝ)) / V.a) (show (1:ℝ) < 2 by norm_num)
  have hp' := (div_le_iff₀' ha).mp hp.le
  let n := max V.L (max p j)
  have hn : 20 ≤ V.a * 2^n := by
    have he : (1:ℝ) ≤ B := Nat.one_le_cast.mpr hB'
    have hh := hp'.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ one_le_two (show p ≤ n by unfold n; omega)) ha.le)
    push_cast at hh
    linarith only [he,hh]
  let W : Annulus := ⟨V.C,V.a,V.A,n,(by norm_num : (1:ℝ) ≤ 20).trans hn⟩
  have hm : Crossing D W w := fun b t htn h => hs b t
    ((show V.L ≤ W.L from le_max_left ..).trans htn) h
  let T := max (max w⁻¹ U) (max (Linear.price K (11*B)^2) ((3*((V.C:ℝ)+1))^3))
  have h₁ : w⁻¹ ≤ T := (le_max_left ..).trans (le_max_left ..)
  have h₂ : U ≤ T := (le_max_right ..).trans (le_max_left ..)
  have h₃ : Linear.price K (11*B)^2 ≤ T := (le_max_left ..).trans (le_max_right ..)
  have h₄ : (3*((W.C:ℝ)+1))^3 ≤ T := (le_max_right ..).trans (le_max_right ..)
  have hdet := Record.Contact.detect (D := D) hB' W.room h₄ (A := W.A) (by
    intro β hb t htn hj
    refine (hm ⟨β,hb⟩ t htn hj).frequently.mono fun N h => ?_
    have he := (le_inv_mul_iff₀ hw).mpr h
    exact he.trans (mul_le_mul h₁ (Record.Contact.mean_le _ _
      ⟨1,Record.Contact.meeting_one W t⟩ (Record.Contact.crossing_le W t))
      (Record.Contact.mean_nonneg ..) (hU.trans_le h₂).le))
  obtain ⟨u,hb,h₅,h₆,h₇,h₈⟩ := Arrival.common hd hc hB' ha (hU.trans_le h₂) hz hdet
    (fun β hβ i l hil h => Linear.tests hK hL hB hr hi h₃ hp' β hβ i l
      (by change i+n ≤ l at hil; unfold n at hil; omega) h)
  refine ⟨W,w,⟨u.B,u.L,u.a,u.A,u.K,u.radius,u.inner,u.pos,u.detect,u.relay,u.outer,?_⟩,
    hn,hw,hm,h₅,h₆⟩
  intro β hβ i l hil h y e he
  rw [h₅,h₆] at he
  rw [hb]
  have hj : j ≤ W.L := (le_max_right ..).trans (le_max_right ..)
  exact (hu β hβ i l (by omega) h y e he).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h₂.trans h₇) (sq_nonneg _)) (relative_pos (in_band hβ).1 _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture
end
