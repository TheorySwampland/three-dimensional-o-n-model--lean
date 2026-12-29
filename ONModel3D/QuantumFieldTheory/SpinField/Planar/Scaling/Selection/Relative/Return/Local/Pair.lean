module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Track
import Mathlib.Tactic.Linarith

/-! Annular propagation bounds the original cylinder pairing at
every integer moment. The gap is chosen before the moment. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Local

open Critical Reference Meet.Reading MeasureTheory
open Recovery.Strong.Magnetic (info info_le)
open Equator.Rigid (normalizedLaw)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Packet Packet.Field
open Packet.Field.Annulus (within beyond band Track High Gap fraction shrink shrink_eq)
open scoped ENNReal

theorem pairing {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    {p : ℕ} {q : ℝ} (hpq : (p:ℝ).HolderConjugate q)
    (hf : MemLp f p μ) (hg : MemLp g (ENNReal.ofReal q) μ) :
    |∫ ω, f ω * g ω ∂μ| ≤ lpNorm f p μ * lpNorm g (ENNReal.ofReal q) μ := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul]
  have hp : (p:ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (show p ≠ 0 from Nat.ne_of_gt (Nat.cast_pos.mp hpq.pos))
  rw [lpNorm_eq_integral_norm_rpow_toReal hp (by simp) hf.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hpq.symm.pos).ne'
      (by simp) hg.aestronglyMeasurable,ENNReal.toReal_natCast,ENNReal.toReal_ofReal hpq.symm.nonneg]
  have hf' : MemLp f (ENNReal.ofReal p) μ := by simpa using hf
  simpa only [one_div] using integral_mul_norm_le_Lp_mul_Lq hpq hf' hg

variable {Q : FieldLaw 2} {Δ α : ℝ} {m p : ℕ} {A : Type}
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    (v : Model Q Δ m A) (R : Spacing)

private theorem high_congr {x y : Field 2 → ℝ} {h : Annulus.Local R x}
    {h' : Annulus.Local R y} (he : x = y) (hh : High v.system h) : High v.system h' := by
  subst y
  exact hh

theorem high_pair (hg : Gap v.system α) (hp : 2 ≤ p) :
    ∃ C ≥ (1:ℝ), ∀ n k t : ℕ, ∀ f : (↥(box n) → A) → ℝ,
      High v.system (v.cylinder f) → (Model.ball n).val / (width k:ℝ) ≤ R.val →
      ∀ Z : Field 2 → ℝ, Measurable[info (beyond 0
        ((width k:ℝ) * ((width m:ℝ)^t * R.val)))] Z →
      (∃ B, ∀ ω, |Z ω| ≤ B) → ∀ q : ℝ, (p:ℝ).HolderConjugate q →
      |∫ ω, mean v.W n f ω * Z ω ∂(normalizedLaw Q).toMeasure| ≤
        C * (((fraction m).val^α)^t *
          lpNorm ((Hilbert.tests v.q).expand (box n) f) p v.q.toMeasure) *
          lpNorm Z (ENNReal.ofReal q) (normalizedLaw Q).toMeasure := by
  obtain ⟨C,hC,h⟩ := Annulus.decay v.system (v.separated R) v.wide
    ((by norm_num : (0:ℝ) ≤ 3).trans hg.1.le) p hp
  refine ⟨C,hC,?_⟩
  intro n k t f hf hn Z hz hb q hpq
  let X := mean v.W n f ∘ Sensor.D Δ k
  have hX : Annulus.Local (shrink (Model.ball n) k) X :=
    (v.cylinder f).scale Δ k (shrink_eq (Model.ball n) k)
  have hh : High v.system hX := by
    unfold High
    rw [(v.cylinder f).read_scale v.system k (shrink_eq (Model.ball n) k)]
    exact hf
  rw [div_eq_mul_inv] at hn
  have hsmall : (shrink (Model.ball n) k).val ≤ R.val := hn
  obtain ⟨Y,hY,hy⟩ := (hX.enlarge hsmall).track (normalizedLaw Q) Δ v.wide
  have h₀ : High v.system hy.first := high_congr v R hY.symm (hh.enlarge hsmall)
  let μ := (normalizedLaw Q).toMeasure
  let W := Z ∘ Sensor.D Δ k ∘ (Sensor.D Δ m)^[t]
  have hZ := hz.mono (info_le _) le_rfl
  obtain ⟨B,hB⟩ := hb
  have hg' : MemLp Z (ENNReal.ofReal q) μ :=
    MemLp.of_bound hZ.aestronglyMeasurable B
      (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (hB ω))
  have hw := (Sensor.preserving v.system.normalized k).comp
    ((Sensor.preserving v.system.normalized m).iterate t)
  have hw' : MemLp W (ENNReal.ofReal q) μ := hg'.comp_measurePreserving hw
  have hw₀ : lpNorm W (ENNReal.ofReal q) μ = lpNorm Z (ENNReal.ofReal q) μ := by
    rw [← toReal_eLpNorm,← toReal_eLpNorm]
    exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hZ.aestronglyMeasurable hw)
  have hz₀ := hz.comp (dilate_beyond Δ k _)
  have he := track_pair hy v.system.normalized (v.separated R) t hz₀ ⟨B,fun _ => hB _⟩
  rw [hY] at he
  have ha := integrate v.system.normalized k (fun ω => mean v.W n f ω * Z ω)
    ((v.cylinder f).measurable.mul hZ)
  rw [← he.trans ha]
  refine (pairing hpq ((hy.local t).mem _ _) hw').trans ?_
  rw [hw₀]
  refine mul_le_mul_of_nonneg_right ((h Y hy (h₀.fades hg) t).trans ?_) lpNorm_nonneg
  rw [hY]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (v.price f k p (by omega))
    (pow_nonneg (Real.rpow_nonneg (fraction m).property.le _) _)) (zero_le_one.trans hC)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Local
end
