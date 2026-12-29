module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Taylor.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Taylor.Affine
import Mathlib.Tactic.Ring

/-! A single uniform remainder for a compact sensor and a varying
compact source. The nonnegative source loss is interpolated only
through positive fields, so the partition lower bound applies on
the entire segment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Taylor

open Critical NonGaussian MeasureTheory Set
open Collision (Window)
open Probe (mean covariance cumulant rawMoment partition field)

theorem estimate :
    ∃ K : ℝ, 0 < K ∧ ∀ {Q : FieldLaw 2} {q f f₀ f₁ f₂ u u₁ u₂ : RealTest}
      {L R B s : ℝ}, FirstZero.RegularLaw Q → Budget Q R L → 0 < R → 0 < B →
      1 ≤ L*R^3*B → s ∈ Ioc (0:ℝ) 1 → Window f → Window u →
      Expansion R B s f f₀ f₁ f₂ → Expansion R B s u 0 u₁ u₂ →
      (∀ t ∈ Icc (-1:ℝ) 0, Window (q+t • u) ∧ Local R B (q+t • u) ∧
        1 ≤ partition Q (q+t • u)) →
      |mean Q (q-u) f - (mean Q q f₀ + slope Q q f₀ f₁ u₁ * s +
        quadratic Q q f₀ f₁ f₂ u₁ u₂ * s^2)| ≤ K*(L*R^3*B)^8*s^3 := by
  obtain ⟨X,hX,hx⟩ := positive
  obtain ⟨Y,hY,hy⟩ := affine
  refine ⟨224*X+108*Y,by positivity,?_⟩
  intro Q q f f₀ f₁ f₂ u u₁ u₂ L R B s hm h hR hB hD hs hF hU hf hu hline
  let D := L*R^3*B
  have hd : 0 < D := zero_lt_one.trans_le hD
  have ht : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2⟩
  have he (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 0) :
      Cost Q D (q+t • u) ∧ 1 ≤ partition Q (q+t • u) := by
    obtain ⟨hw,hl,hz⟩ := hline t ht
    exact ⟨h hB (hl.enlarge hR.le hB.le) hw,hz⟩
  have hq := he 0 ⟨neg_nonpos.mpr zero_le_one,le_rfl⟩
  rw [zero_smul,add_zero] at hq
  have hz := (hx hm hq.1 hD hq.2).signed h hR hB (mul_nonneg hX.le
    (pow_nonneg hd.le _)) hm hq.1.1
  have hv := hz.insert hm hq.1.1 hs hf hu
  have ha := hf.value ht
  have hb := hu.constant ht
  rw [mul_comm 4] at ha
  rw [sub_zero,show 3*B*s=B*(3*s) by ring] at hb
  have hp : 0 < 3*s := mul_pos (by norm_num) hs.1
  have h₁ := h.cost hR hB (by norm_num : (0:ℝ) < 4) ha hF
  have h₂ := h.cost hR hB hp hb hU
  have hw := hy hm hq.1.1 hF hU hD (mul_pos hd (by norm_num : (0:ℝ) < 4))
    (mul_pos hd hp) h₁.2 h₂.2 (fun t ht => ⟨(he t ht).1.1,(he t ht).1.2,(he t ht).2⟩)
  exact ((abs_sub_le _ _ _).trans (add_le_add hw hv)).trans_eq (by unfold D; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Taylor
