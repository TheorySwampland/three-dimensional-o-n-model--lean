module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Volume
import Mathlib.Tactic.Positivity

/-! Combine the transported field term and every driven signed
insertion in the actual finite-event report. The resulting rate is
uniform over all starting widths and all high-band cylinders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Model

open Critical MeasureTheory Reference Meet.Reading
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Equator.Rigid (normalizedLaw)
open Recovery.Layer.Band.Tree (extent)
open Annulus (High Gap ratio ratio_pos ratio_lt volume volume_pos paid correction_paid)
open scoped Classical

variable {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} {A : Type}
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    (v : Model Q Δ m A) {p : ℕ} {α R : ℝ}

theorem late (hp : 2 ≤ p) (hg : Gap v.system α) (hR : max (3/4:ℝ) (ratio m α) < R) :
    ∃ C ≥ (1:ℝ), ∀ (t n : ℕ) (x : v.U.Sym v.fixed) (f : (↥(box n) → A) → ℝ),
      (v.U.I v.fixed x).val = (Hilbert.tests v.q).expand (box n) f →
      High v.system (v.cylinder f) →
      2*((n:ℝ)+1)/(width (extent m t):ℝ) < v.radius.val/2 →
      ∀ k, let F := v.U.I v.fixed x
        lpNorm ((v.power (t+1+k)) F).val p v.q.toMeasure ≤
          C * (R^k * (volume m t * lpNorm F.val p v.q.toMeasure)) := by
  have ha : 0 ≤ α := (by norm_num : (0:ℝ) ≤ 3).trans hg.1.le
  obtain ⟨D,hD,hdec⟩ := Annulus.decay v.system (v.separated v.radius) v.wide ha p hp
  obtain ⟨C,hC,hfor⟩ := Annulus.forced (v.contract v.u v.room.le v.narrow)
    (v.damped v.u v.room.le v.narrow p hp) hp (ratio_pos m α).le hR
  obtain ⟨κ,hκ,hW⟩ := v.actual.positive
  let E := 6 + 4*(width m:ℝ)^3*D
  have hD₀ := zero_le_one.trans hD
  have hE : 6 ≤ E := le_add_of_nonneg_right (by positivity)
  have hE₀ : 0 ≤ E := (by norm_num : (0:ℝ) ≤ 6).trans hE
  refine ⟨D + κ⁻¹*C*E,hD.trans (le_add_of_nonneg_right (by positivity)),
    fun t n x f hx hf ht => ?_⟩
  obtain ⟨Y,V,hy,hH,h₀,hinit⟩ := v.initial x f hx hf ht
  let F := v.U.I v.fixed x
  let B := volume m t * lpNorm F.val p v.q.toMeasure
  have hB : 0 ≤ B := mul_nonneg (volume_pos _ _).le lpNorm_nonneg
  have hc (k : ℕ) : lpNorm (Y k) p (normalizedLaw Q).toMeasure ≤
      D * (((Annulus.fraction m).val^α)^k * lpNorm F.val p v.q.toMeasure) :=
    (hdec Y hy (hH.fades hg) k).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hinit p hp).1
        (pow_nonneg (Real.rpow_nonneg (Annulus.fraction m).property.le _) _)) hD₀)
  obtain ⟨U,Z,hu,hz,hN,he,hstage⟩ := h₀.track (F := F) hy
  have hi : lpNorm (Variation (U 0)) p (normalizedLaw Q).toMeasure ≤ E*B := by
    rw [hu]
    refine (hinit p hp).2.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hE hB
  have hs := hfor U Z (E*B) (mul_nonneg hE₀ hB) (hu.symm ▸ h₀.tangent) hi hz
    (fun k => (hN k p (by omega)).trans (correction_paid t k lpNorm_nonneg (hc k))) he
  intro k F'
  have hl : volume m (t+k) * lpNorm (Y k) p (normalizedLaw Q).toMeasure ≤ R^k * (D*B) :=
    (paid t k (hc k)).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (ratio_pos m α).le (max_lt_iff.mp hR).2.le k) (mul_nonneg hD₀ hB))
  refine ((hstage k).bound (F := v.power (t+1+k) F) (hy.local k) hp hκ hW).trans ?_
  refine (add_le_add hl (mul_le_mul_of_nonneg_left (hs k) (inv_nonneg.mpr hκ.le))).trans_eq ?_
  change R^k * (D*B) + κ⁻¹ * (C*(R^k*(E*B))) = (D+κ⁻¹*C*E)*(R^k*B)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Model
end
