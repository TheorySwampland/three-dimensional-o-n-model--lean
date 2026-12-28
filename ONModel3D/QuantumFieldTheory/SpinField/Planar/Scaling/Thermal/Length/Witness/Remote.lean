module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Witness.Complete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Ready

/-! The remote-mass estimate applies simultaneously to all
subwindows of every surviving path once the witness cost exceeds
a constant times the sixth power of the radius ratio. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Witness

open StatisticalMechanics.PhaseDiagram
open Remote (Ready Scale)
open Weak.Lower (portion cutoff allowance)
open Packing (density density_pos)
open Current.Twist.Row.Jump (selected share)
open NonGaussian.Bridge (response)
open Arrival (visit cube)

variable {β : Band} {A ξ C : ℝ} {N L i B K M t : ℕ} {z : Site} {D : Finset Site}
    (w : Witness β A N L i)

theorem cutoff_le (hA : 0 < A) (ht : 1 ≤ t)
    (hc : C * ((↑(2^i:ℕ):ℝ) / t)^6 ≤ allowance (portion B) * A) :
    C * (density β i / A * (w.window.card:ℝ)^2) ≤
      cutoff (portion B) β (2^i) t * (w.window.card:ℝ)^2 := by
  have ht' : (0:ℝ) < t := Nat.cast_pos.mpr ht
  have he : C / A ≤ allowance (portion B) * ((t:ℝ) / (↑(2^i:ℕ):ℝ))^6 := by
    rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)] at hc
    rw [div_pow,← mul_div_assoc,div_le_div_iff₀ hA (by positivity)]
    exact hc.trans_eq (by ring)
  rw [cutoff,Weak.level_sq (in_band β.property)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (density_pos (in_band β.property) i).le) (sq_nonneg _))
  exact le_of_eq (by rw [show density β i = X β (2^i) / (↑(2^i:ℕ):ℝ)^3 from rfl]; ring)

theorem ready (hL : 4 ≤ L) (hA : 0 < A) (a : Scale K B M)
    (ht : 1 ≤ t) (hh : M*t ≤ 2^i)
    (hc : C * ((↑(2^i:ℕ):ℝ) / t)^6 ≤ allowance (portion B) * A)
    (hz : z ∈ box (2*2^i)) (hd : ∀ x ∈ D, x-z ∈ box (3*t)) (hD : (t:ℝ)^3 ≤ D.card)
    {r : ↥(box N) → ℝ} (hr : r ≤ w.q)
    (hl : w.loss r ≤ C * (density β i / A * (w.window.card:ℝ)^2)) :
    Ready w.base r w.sample β B (2^i) t D := by
  have hclear : Linear.Clear w.q w.z (4*2^i) := by
    have hu := w.clear.shift (u := 0) (r := 4*2^i) (by
      rw [norm_zero,zero_add]
      exact Nat.cast_le.mpr (Nat.mul_le_mul_right _ hL))
    rwa [add_zero] at hu
  exact (a.free (in_band β.property) ht hh hz hd hD hclear hr
    (hl.trans (w.cutoff_le hA ht hc))).2

theorem complete_selected (hL : 4 ≤ L) (hA : 0 < A) (a : Scale K B M)
    (hi : Weak.Peak β i) (ht : 1 ≤ t) (hh : M*t ≤ 2^i)
    (hc : 2 * ((↑(2^i:ℕ):ℝ) / t)^6 ≤ allowance (portion B) * A)
    (hξ : 0 ≤ ξ) (hu : ξ * (127:ℝ)^3 ≤ portion B/8) :
    ∃ δ > (0:ℝ),
      (visit w.base w.q w.a w.b (cube w.z (2^i))).toReal <
        2 * (screen w.base w.q w.a w.b (cube w.z (2^i)) w.loss δ).toReal ∧
      ∀ r, r ≤ w.q → w.loss r ≤ δ →
        ∀ z ∈ box (2*2^i), ∀ D : Finset Site, (∀ x ∈ D, x-z ∈ box (3*t)) →
          (t:ℝ)^3 ≤ D.card →
          share (portion B) β (2^i) * (w.window.card:ℝ) * D.card ≤
            ∑ v ∈ selected w.base r w.sample β ξ D (2^i) K t z,
              ∑ u ∈ D, response w.base r (w.sample u) (w.sample v) := by
  have hd := density_pos (in_band β.property) i
  have h₀ := w.card_pos
  refine ⟨_,?_,w.complete (by omega) hA,?_⟩
  · positivity
  intro r hr hl z hz D hu' hD
  exact (w.ready hL hA a ht hh hc hz hu' hD hr hl).mass a (in_band β.property) hi
    ht hh hz hu' hξ hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Witness
