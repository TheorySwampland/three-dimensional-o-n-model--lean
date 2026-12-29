module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Initial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius

/-! The exterior letter is measured in the initial lattice unit.
Scale it together with the annular track so each intermediate
projection preserves the pairing at the original separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Local

open Critical Reference MeasureTheory QFTInfra.Foundation Stress
open Recovery.Strong.Magnetic (info info_le info_mono evaluate)
open Equator.Rigid (normalizedLaw)
open Recovery.Letter.Restart (wide)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress.Geometry (radius_smul interaction_radius)
open Packet Packet.Field
open Packet.Field.Annulus (within beyond band Track)

variable {Q μ : FieldLaw 2} {Δ : ℝ} {m : ℕ} {R : Spacing}
    {Z : Field 2 → ℝ} {r : ℝ}

theorem dilate_beyond (Δ : ℝ) (m : ℕ) (r : ℝ) :
    @Measurable (Field 2) (Field 2) (info (beyond 0 r)) (info (beyond 0 ((width m:ℝ) * r))) (Sensor.D Δ m) := by
  unfold info
  apply measurable_comap_iff.mpr
  let _ : MeasurableSpace (Field 2) := info (beyond 0 r)
  refine Measurable.of_eval fun f => ?_
  let e := (Dilation.space (wide m)).toHomeomorph
  have hc : HasCompactSupport ⇑(Dilation.pull (wide m) f.val) :=
    f.property.1.comp_homeomorph e
  have hs : tsupport ⇑(Dilation.pull (wide m) f.val) ⊆ beyond 0 r := by
    intro y hy
    have ht := f.property.2 (tsupport_comp_subset_preimage ⇑f.val e.continuous hy)
    change (width m:ℝ) * r ≤ Critical.Interaction.radius ((width m:ℝ) • y-0) at ht
    change r ≤ Critical.Interaction.radius (y-0)
    have hw : 0 < (width m:ℝ) := Nat.cast_pos.mpr (width_pos _)
    rw [sub_zero,interaction_radius,radius_smul hw.le,← interaction_radius] at ht
    rw [sub_zero]
    exact (mul_le_mul_iff_right₀ hw).mp ht
  exact measurable_const.mul (evaluate hc hs)

theorem iterate_beyond (Δ : ℝ) (m n : ℕ)
    (hz : Measurable[info (beyond 0 ((width m:ℝ)^n * r))] Z) :
    Measurable[info (beyond 0 r)] (Z ∘ (Sensor.D Δ m)^[n]) := by
  induction n generalizing Z with
  | zero => rw [pow_zero,one_mul] at hz; exact hz
  | succ n ih =>
    rw [Function.iterate_succ',← Function.comp_assoc]
    rw [pow_succ',mul_assoc] at hz
    exact ih (hz.comp (dilate_beyond Δ m _))

theorem integrate (hμ : ConformalLaw μ Δ) (m : ℕ) (X : Field 2 → ℝ) (hx : Measurable X) :
    (∫ ω, X (Sensor.D Δ m ω) ∂μ.toMeasure) = ∫ ω, X ω ∂μ.toMeasure := by
  have hd := Sensor.preserving hμ m
  have h := integral_map hd.measurable.aemeasurable
    (hx.aestronglyMeasurable : AEStronglyMeasurable X
      (μ.toMeasure.map (Sensor.D Δ m)))
  rw [hd.map_eq] at h
  exact h.symm

theorem track_pair {Y : ℕ → Field 2 → ℝ} (h : Track μ Δ R m Y)
    (hμ : ConformalLaw μ Δ)
    (hs : Recovery.Separation.Conditional μ (within 0 R.val) (beyond 0 R.val) (band 0 R.val))
    (n : ℕ) (hz : Measurable[info (beyond 0 ((width m:ℝ)^n * R.val))] Z)
    (hb : ∃ B, ∀ ω, |Z ω| ≤ B) :
    (∫ ω, Y n ω * (Z ∘ (Sensor.D Δ m)^[n]) ω ∂μ.toMeasure) =
      ∫ ω, Y 0 ω * Z ω ∂μ.toMeasure := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hm := iterate_beyond Δ m (n+1) hz
    have hZ : Measurable[info (beyond 0 ((width m:ℝ)^n * R.val))] Z := by
      refine hz.mono (info_mono fun y hy => ?_) le_rfl
      have hw : 1 ≤ (width m:ℝ) := le_trans (by norm_num : (1:ℝ) ≤ 2) h.wide.le
      exact le_trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hw (Nat.le_succ n)) R.property.le) hy
    obtain ⟨B,hB⟩ := hb
    rw [(h.next n).remote (h.scaled n) hs _ hm ⟨B,fun _ => hB _⟩,← ih hZ]
    rw [Function.iterate_succ,← Function.comp_assoc]
    exact integrate hμ m _ ((h.local n).measurable.mul
      ((iterate_beyond Δ m n hZ).mono (info_le _) le_rfl))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Local
end
