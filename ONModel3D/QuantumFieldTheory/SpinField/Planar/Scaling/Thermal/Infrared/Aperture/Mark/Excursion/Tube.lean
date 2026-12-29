module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Excursion.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion.Size

/-! A second change of endpoint is permitted on the graph left by
the first. Both prices refer to one common temperature and scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Excursion

open Filter
open scoped Topology InnerProductSpace

open MeasureTheory NonGaussian Bridge Bridge.Chain
open StatisticalMechanics.PhaseDiagram
open Thermal.Length
open Length.Arrival
open scoped ENNReal Classical

variable {N i j t r m : ℕ} {o z : Site} {q : ↥(box N) → ℝ} {a b x y : ↥(box N)}
variable (τ : Band)
local notation "ν" => XY.freeState τ
local notation "G" => Clock.graph τ N

open Current.Twist.Row.Aperture.Excursion (Room Shell Clean outside read split Size mean mean_measurable mean_mono factor)
open Current.Twist.Row.Aperture.Excursion renaming leg → branch
open Clock (WeakHit)
open Threshold (axial)
open Qualification (amplitude)

variable {B L U R s : ℕ} {K C T : ℝ}

theorem middle (hij : i ≤ j)
    (hL : 4 ≤ L) (hT : 0 ≤ T) (hr : Linear.Root (in_band τ.property).1.le T N L i)
    (ht : t = (L+8)*2^i)
    (hq : Linear.Clear q z (10*t)) (hx : ¬ cube z (10*t) x) (hy : ¬ cube z (10*t) y) :
    Arrival.visit G q x y (cube z t) ≤
      ENNReal.ofReal (Linear.price T (L+8)^2 / axial ν (2^j)) *
        (mean G (box (3*t)) (place N z) y q * mean G (box (3*t)) (place N z) x q) := by
  have hβ := in_band τ.property
  have hh := hr.product_bound hβ hT hL (B := L+8) (by omega) ht.ge ht.le hq hx hy
  have hax : axial ν (2^j) ≤ g τ i := by
    exact (Length.Return.Active.band τ).regular.axial_antitone (Nat.pow_le_pow_right (by decide : 0 < 2) hij)
  have h₀ := (Length.Return.Active.band τ).axial_pos (2^j)
  have hv := (mul_le_mul_of_nonneg_left hax ENNReal.toReal_nonneg).trans hh
  let m := fun a => Linear.mean (N := N) (in_band τ.property).1.le q a z (3*t)
  have hp : ∀ a, 0 ≤ m a := fun _ => Linear.mean_nonneg _
  change _ ≤ ENNReal.ofReal _ * (ENNReal.ofReal (m y) * ENNReal.ofReal (m x))
  rw [mul_comm (ENNReal.ofReal (m y)),← ENNReal.ofReal_mul (hp x),
    ← ENNReal.ofReal_mul (by positivity),div_mul_eq_mul_div]
  refine (ENNReal.ofReal_toReal (visit_finite G hq.nonneg)).ge.trans
    (ENNReal.ofReal_le_ofReal ((le_div_iff₀ h₀).mpr ?_))
  rw [product_eq] at hv
  exact hv

/-- The two exit sets are nested. The second entrance may be
sampled in any graph left by the first entrance. -/
theorem tube (hB : 10 ≤ B) (hK : 0 < K)
    (hs : Scale τ i j C) (hij : i ≤ j) (ht : ∀ z, WeakHit τ B K N i z)
    (hL : 4 ≤ L) (hT : 0 ≤ T) (hr : Linear.Root (in_band τ.property).1.le T N L i)
    (h : Size B L U i r s R t) (hw : Shell o z R t (10*t)) (hN : Room N o R)
    (hx : dist x.val o ≤ 2^i) (hy : dist y.val o ≤ 2^i)
    (ha : 4*(R:ℝ) ≤ dist a.val o) (hb : 4*(R:ℝ) ≤ dist b.val o) :
    read G 1 x y (cube z t) (fun p => branch G x a p * branch G y b p) ≤
      ENNReal.ofReal (Linear.price T (L+8)^2 / axial ν (2^j)) *
        ENNReal.ofReal (factor U K C * axial ν (2^j) * amplitude ν (2^j)) ^ 2 := by
  obtain ⟨hU,_,_,h₁,h₂,h₃⟩ := h.basic
  have hd : 0 < (2:ℝ)^i := by positivity
  have he : 4*(2:ℝ)^i ≤ r := by exact_mod_cast h₁
  have hf : (r:ℝ) ≤ s := Nat.cast_le.mpr h₂
  have hu : 8*(s:ℝ) ≤ R := by exact_mod_cast h₃
  have hh := h.cap
  have hi := h.inner
  have hsub : ∀ w : ↥(box N), cube z t w → outside o r w :=
    fun w hmem => hf.trans (h.target hw w hmem)
  have hn : (box (3*t)).Nonempty := ⟨0,by simp [Critical.mem_box_norm]⟩
  refine split G zero_le_one
    (show ¬ outside o r x from not_le.mpr (by linarith only [hx,hd,he]))
    (show ¬ outside o s y from not_le.mpr (by linarith only [hy,hd,he,hf]))
    hsub (h.target hw) (mean_measurable G (box (3*t)) (place N z))
    (mean_mono _ _ _) ?_ ?_ ?_

  · refine restore τ hB hK hs hij ht (hN.mono (by omega)) hi hU (by omega)
      zero_le_one le_rfl (fun _ _ => rfl) hx (by linarith only [ha,hf,hu]) _ _ hn ?_
    intro w hw'
    obtain ⟨hw₁,hw₂⟩ := h.samples hw hN ha w hw'
    exact ⟨(mul_le_mul_of_nonneg_left hf zero_le_two).trans hw₁,hw₂⟩
  · intro v p hp
    exact restore τ hB hK hs hij ht (hN.mono (by omega)) (hi.trans h₂) hU (by omega)
      hp.nonnegative hp.decrease (clean_enter τ hp h.gap) hy (by linarith only [hb,hu])
      _ _ hn (h.samples hw hN hb)
  · intro v p hp w q hq
    have hc : Clean q o R := by
      intro d hd'
      have h₄ : outside o s d := by
        change (s:ℝ) ≤ _
        linarith only [hu,hd',Nat.cast_nonneg (α := ℝ) s]
      exact (hq.intact d h₄).trans (hp.intact d (hf.trans h₄))
    have hds : 1 ≤ (s:ℝ) := by
      exact_mod_cast (show 1 ≤ s by have := one_le_pow₀ (n := i) (show 1 ≤ (2:ℕ) by decide); omega)
    have hR : 0 < R := by
      have : 0 < (R:ℝ) := by linarith only [hu,hds]
      exact Nat.cast_pos.mp this
    refine middle τ hij hL hT hr h.width
      (hw.clear hq.nonnegative (hq.decrease.trans hp.decrease) hc hN)
      (hw.out hR ?_) (hw.out hR ?_)
    · linarith only [entered_dist τ hq,hu,hds]
    · linarith only [entered_dist τ hp,hu,hds,hf]
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Excursion
end
