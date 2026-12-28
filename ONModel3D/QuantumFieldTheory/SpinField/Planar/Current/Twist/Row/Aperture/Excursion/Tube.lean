module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion.Size

/-! For each cube meeting the outer shell, both marked legs can be
paid at the same macroscopic amplitude. No price depends on the
particular entrance site or on the sequence of remaining tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion

open MeasureTheory NonGaussian Bridge Bridge.Chain
open Scaling.Thermal.Length.Arrival
open Chosen (graph Law)
open scoped ENNReal Classical

variable {N i j t r m : ℕ} {o z : Site} {q : ↥(box N) → ℝ} {a b x y : ↥(box N)}

open Scaling.Record.Contact (WeakHit)
open Scaling.Thermal.Length
open Threshold (betaChi_pos axial axial_pos)
open Qualification (amplitude amplitude_pos)

variable {ν : Law} {B L U R s : ℕ} {K C T : ℝ}

/-- The two exit sets are nested. The second entrance may be
sampled in any graph left by the first entrance. -/
theorem tube (hν : IsFreeBoundaryState betaChi ν) (hB : 10 ≤ B) (hK : 0 < K)
    (hs : Scale ν i j C) (hij : i ≤ j) (ht : ∀ z, WeakHit ν B K N i z)
    (hL : 4 ≤ L) (hT : 0 ≤ T) (hr : Linear.Root betaChi_pos.le T N L i)
    (h : Size B L U i r s R t) (hw : Shell o z R t (10*t)) (hN : Room N o R)
    (hx : dist x.val o ≤ 2^i) (hy : dist y.val o ≤ 2^i)
    (ha : 4*(R:ℝ) ≤ dist a.val o) (hb : 4*(R:ℝ) ≤ dist b.val o) :
    read (graph N) 1 x y (cube z t) (fun p => leg (graph N) x a p * leg (graph N) y b p) ≤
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
  refine split (graph N) zero_le_one
    (show ¬ outside o r x from not_le.mpr (by linarith only [hx,hd,he]))
    (show ¬ outside o s y from not_le.mpr (by linarith only [hy,hd,he,hf]))
    hsub (h.target hw) (mean_measurable (graph N) (box (3*t)) (place N z))
    (mean_mono _ _ _) ?_ ?_ ?_

  · refine restore hν hB hK hs hij ht (hN.mono (by omega)) hi hU (by omega)
      zero_le_one le_rfl (fun _ _ => rfl) hx (by linarith only [ha,hf,hu]) _ _ hn ?_
    intro w hw'
    obtain ⟨hw₁,hw₂⟩ := h.samples hw hN ha w hw'
    exact ⟨(mul_le_mul_of_nonneg_left hf zero_le_two).trans hw₁,hw₂⟩
  · intro v p hp
    exact restore hν hB hK hs hij ht (hN.mono (by omega)) (hi.trans h₂) hU (by omega)
      hp.nonnegative hp.decrease (clean_enter hp h.gap) hy (by linarith only [hb,hu])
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
    refine middle hν hij hL hT hr h.width
      (hw.clear hq.nonnegative (hq.decrease.trans hp.decrease) hc hN)
      (hw.out hR ?_) (hw.out hR ?_)
    · linarith only [entered_dist hq,hu,hds]
    · linarith only [entered_dist hp,hu,hds,hf]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion
end
