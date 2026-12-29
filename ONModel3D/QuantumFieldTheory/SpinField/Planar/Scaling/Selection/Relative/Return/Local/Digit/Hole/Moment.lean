module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Hole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair

/-! The annular (L^p) iteration applies to any physical cutoff.
Moving the exterior test back leaves its norm and the centered
interior spectrum unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Digit.Hole

open Critical Reference MeasureTheory Stress Meet.Reading
open QFTInfra.Foundation (Point)
open Letter.Packet Letter.Packet.Field
open Letter.Packet.Field.Annulus (beyond shrink shrink_eq fraction Fades)
open Letter.Period.Local (dilate_beyond track_pair integrate pairing)
open Equator.Rigid (normalizedLaw normalizedKernel)
open Stress.Insertion.Radial (Band UnitRadius flow_symm band_invariant band_gap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Planar.Recovery.Strong.Magnetic (info info_le info_mono)
open scoped Classical ENNReal RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ B : ℝ}

theorem cutoff_gap (s : Radial.System Q Δ) (B : ℝ) :
    ∃ α ∈ Set.Ioo B (B+1),
      Band (magneticExtension (normalizedKernel Q)) Δ α =
        Band (magneticExtension (normalizedKernel Q)) Δ B := by
  obtain ⟨α,ha,hb,he⟩ := band_gap s.geometry.conformal s.geometry.bounded
    (show B < B+1/2 by linarith) (s.finite (B+1/2))
  exact ⟨α,⟨ha,lt_of_le_of_lt hb (by linarith)⟩,he⟩

private theorem orthogonal_enlarge {r R : Spacing} {X : Field 2 → ℝ}
    {s : Radial.System Q Δ} (h : Annulus.Local r X) (hr : r.val ≤ R.val)
    (hh : h.read s ∈ (Band (magneticExtension (normalizedKernel Q)) Δ B)ᗮ) :
    (h.enlarge hr).read s ∈ (Band (magneticExtension (normalizedKernel Q)) Δ B)ᗮ := by
  let t : Spacing := ⟨r.val/R.val,div_pos r.property R.property⟩
  have ht : UnitRadius t.val := ⟨t.property,(div_le_one R.property).mpr hr⟩
  have hd : r.val = R.val*t.val := (mul_div_cancel₀ _ R.property.ne').symm
  rw [h.nested s hd ht.2]
  apply (Submodule.mem_orthogonal _ _).mpr
  intro z hz
  rw [← flow_symm s.geometry.conformal s.geometry.bounded ht]
  exact (Submodule.mem_orthogonal _ _).mp hh _ (band_invariant s.geometry.conformal
    s.geometry.bounded ht B z hz)

private theorem orthogonal_congr {R : Spacing} {X Y : Field 2 → ℝ} {s : Radial.System Q Δ}
    {h : Annulus.Local R X} {h' : Annulus.Local R Y} (he : X = Y)
    (hh : h.read s ∈ (Band (magneticExtension (normalizedKernel Q)) Δ B)ᗮ) :
    h'.read s ∈ (Band (magneticExtension (normalizedKernel Q)) Δ B)ᗮ := by
  subst Y
  exact hh

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m p : ℕ} (v : Model Q Δ m A) (R : Spacing)

theorem center_pair (hB : 0 ≤ B) (hp : 2 ≤ p) :
    ∃ C ≥ (1:ℝ), ∀ n k t : ℕ, ∀ f : (↥(box n) → A) → ℝ,
      (v.cylinder f).read v.system ∈ (Band (magneticExtension (normalizedKernel Q)) Δ B)ᗮ →
      (Model.ball n).val / (width k:ℝ) ≤ R.val →
      ∀ Z : Field 2 → ℝ, Measurable[info (beyond 0
        ((width k:ℝ) * ((width m:ℝ)^t * R.val)))] Z →
      (∃ M, ∀ ω, |Z ω| ≤ M) → ∀ q : ℝ, (p:ℝ).HolderConjugate q →
      |∫ ω, mean v.W n f ω * Z ω ∂(normalizedLaw Q).toMeasure| ≤
        C * (((fraction m).val^B)^t *
          lpNorm ((Hilbert.tests v.q).expand (box n) f) p v.q.toMeasure) *
          lpNorm Z (ENNReal.ofReal q) (normalizedLaw Q).toMeasure := by
  obtain ⟨C,hC,h⟩ := Annulus.decay v.system (v.separated R) v.wide hB p hp
  refine ⟨C,hC,?_⟩
  intro n k t f hf hn Z hz hb q hpq
  let X := mean v.W n f ∘ Sensor.D Δ k
  have hX : Annulus.Local (shrink (Model.ball n) k) X :=
    (v.cylinder f).scale Δ k (shrink_eq (Model.ball n) k)
  have horth : hX.read v.system ∈ (Band (magneticExtension (normalizedKernel Q)) Δ B)ᗮ := by
    rw [(v.cylinder f).read_scale v.system k (shrink_eq (Model.ball n) k)]
    exact hf
  rw [div_eq_mul_inv] at hn
  have hsmall : (shrink (Model.ball n) k).val ≤ R.val := hn
  obtain ⟨Y,hY,hy⟩ := (hX.enlarge hsmall).track (normalizedLaw Q) Δ v.wide
  have h₀ : hy.first.read v.system ∈ (Band (magneticExtension (normalizedKernel Q)) Δ B)ᗮ :=
    orthogonal_congr hY.symm (orthogonal_enlarge hX hsmall horth)
  have hfade : Fades v.system hy.first B := by
    intro u hu
    exact (Multiple.Expansion.orthogonal_decay v.system.geometry.conformal
      v.system.geometry.bounded hB hu h₀).trans
      (mul_le_mul_of_nonneg_left (hy.first.read_norm v.system) (Real.rpow_nonneg hu.1.le _))
  let μ := (normalizedLaw Q).toMeasure
  let W := Z ∘ Sensor.D Δ k ∘ (Sensor.D Δ m)^[t]
  have hZ := hz.mono (info_le _) le_rfl
  obtain ⟨M,hM⟩ := hb
  have hg : MemLp Z (ENNReal.ofReal q) μ :=
    MemLp.of_bound hZ.aestronglyMeasurable M
      (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (hM ω))
  have hw := (Sensor.preserving v.system.normalized k).comp
    ((Sensor.preserving v.system.normalized m).iterate t)
  have hw' : MemLp W (ENNReal.ofReal q) μ := hg.comp_measurePreserving hw
  have hw₀ : lpNorm W (ENNReal.ofReal q) μ = lpNorm Z (ENNReal.ofReal q) μ := by
    rw [← toReal_eLpNorm,← toReal_eLpNorm]
    exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hZ.aestronglyMeasurable hw)
  have hz₀ := hz.comp (dilate_beyond Δ k _)
  have he := track_pair hy v.system.normalized (v.separated R) t hz₀ ⟨M,fun _ => hM _⟩
  rw [hY] at he
  have ha := integrate v.system.normalized k (fun ω => mean v.W n f ω * Z ω)
    ((v.cylinder f).measurable.mul hZ)
  rw [← he.trans ha]
  refine (pairing hpq ((hy.local t).mem _ _) hw').trans ?_
  rw [hw₀]
  refine mul_le_mul_of_nonneg_right ((h Y hy hfade t).trans ?_) lpNorm_nonneg
  rw [hY]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (v.price f k p (by omega))
    (pow_nonneg (Real.rpow_nonneg (fraction m).property.le _) _)) (zero_le_one.trans hC)

theorem shifted_pair (hB : 0 ≤ B) (hp : 2 ≤ p) :
    ∃ C ≥ (1:ℝ), ∀ n k t : ℕ, ∀ f : (↥(box n) → A) → ℝ,
      (v.cylinder f).read v.system ∈ (Band (magneticExtension (normalizedKernel Q)) Δ B)ᗮ →
      (Model.ball n).val / (width k:ℝ) ≤ R.val →
      ∀ (x : Point 2) (Z : Field 2 → ℝ), Measurable[info (beyond x
        ((width k:ℝ) * ((width m:ℝ)^t * R.val)))] Z →
      (∃ M, ∀ ω, |Z ω| ≤ M) → ∀ q : ℝ, (p:ℝ).HolderConjugate q →
      |∫ ω, mean v.W n f (Annulus.move x ω) * Z ω ∂(normalizedLaw Q).toMeasure| ≤
        C * (((fraction m).val^B)^t *
          lpNorm ((Hilbert.tests v.q).expand (box n) f) p v.q.toMeasure) *
          lpNorm Z (ENNReal.ofReal q) (normalizedLaw Q).toMeasure := by
  obtain ⟨C,hC,h⟩ := center_pair v R hB hp
  refine ⟨C,hC,?_⟩
  intro n k t f hf hn x Z hz hb q hpq
  let Y := Z ∘ Annulus.move (-x)
  have hy := Annulus.move_back hz
  have hb' : ∃ M, ∀ ω, |Y ω| ≤ M := by
    obtain ⟨M,hM⟩ := hb
    exact ⟨M,fun ω => hM _⟩
  have hnorm :
      lpNorm Y (ENNReal.ofReal q) (normalizedLaw Q).toMeasure =
        lpNorm Z (ENNReal.ofReal q) (normalizedLaw Q).toMeasure := by
    rw [← toReal_eLpNorm,← toReal_eLpNorm]
    exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving
      (hz.mono (info_le _) le_rfl).aestronglyMeasurable
      (Annulus.move_preserving v.system.normalized (-x)))
  have he := Annulus.move_integral v.system.normalized x (fun ω => mean v.W n f ω * Y ω)
  have hvalue : (∫ ω, mean v.W n f (Annulus.move x ω) * Z ω ∂(normalizedLaw Q).toMeasure) =
      ∫ ω, mean v.W n f ω * Y ω ∂(normalizedLaw Q).toMeasure := by
    simpa only [Y,Function.comp_apply,Annulus.move_add,neg_add_cancel,Annulus.move_zero] using he
  rw [hvalue,← hnorm]
  exact h n k t f hf hn Y hy hb' q hpq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Digit.Hole
end
