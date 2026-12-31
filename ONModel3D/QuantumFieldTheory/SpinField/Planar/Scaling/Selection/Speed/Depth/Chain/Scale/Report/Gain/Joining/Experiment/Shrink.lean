module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Reference.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Unit

/-! Use the inverse dilation to put the terminal field of the fine reader in
the units of its mother. Both choices preserve the same normalized law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical NonGaussian Filter MeasureTheory Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (child)
open Recovery.Letter (Word)
open Recovery.Letter.Restart (wide)
open Selection.Letter.Packet.Sensor (D commute)
open UniqueCFT.Report (Law)
open Equator.Rigid (normalizedLaw)
open Meet.Restart (Tight)
open scoped Classical Topology

namespace Reading

variable {A : Type} [Fintype A] {Q : FieldLaw 2} {Δ : ℝ} {W : Reader A} {m : ℕ}

def reciprocalWidth (m : ℕ) : Spacing :=
  ⟨(width m : ℝ)⁻¹,inv_pos.mpr (Nat.cast_pos.mpr (width_pos m))⟩

def shrink (Δ : ℝ) (m : ℕ) (ω : Field 2) : Field 2 :=
  ((width m:ℝ)^3 / (width m:ℝ)^Δ)⁻¹ • (ω.comp (Dilation.pull (reciprocalWidth m)))

theorem measurable_shrink (Δ : ℝ) (m : ℕ) : Measurable (shrink Δ m) :=
  (continuous_const_smul _).measurable.comp
    ((Dilation.pull (reciprocalWidth m)).precomp ℝ).continuous.measurable

theorem restore (Δ : ℝ) (m : ℕ) (ω : Field 2) : D Δ m (shrink Δ m ω) = ω := by
  have hw : 0 < (width m:ℝ) := Nat.cast_pos.mpr (width_pos m)
  have he : (width m:ℝ)^3 / (width m:ℝ)^Δ ≠ 0 :=
    div_ne_zero (pow_ne_zero _ hw.ne') (Real.rpow_pos_of_pos hw Δ).ne'
  apply ContinuousLinearMap.ext
  intro f
  have hf : Dilation.pull (reciprocalWidth m) (Dilation.pull (wide m) f) = f := by
    apply SchwartzMap.ext
    intro x
    change f ((width m:ℝ) • (width m:ℝ)⁻¹ • x) = _
    rw [smul_inv_smul₀ hw.ne']
  change ((width m:ℝ)^3 / (width m:ℝ)^Δ) • (((width m:ℝ)^3 / (width m:ℝ)^Δ)⁻¹ • ω (Dilation.pull (reciprocalWidth m) (Dilation.pull (wide m) f))) = _
  rw [hf,smul_inv_smul₀ he]

theorem preserving (h : Stress.ConformalLaw Q Δ) (m : ℕ) :
    MeasurePreserving (shrink Δ m) (normalizedLaw Q).toMeasure (normalizedLaw Q).toMeasure := by
  have ht : Stress.ConformalLaw (normalizedLaw Q) Δ :=
    Recovery.Layer.Match.Sphere.conformal_map h _
  have hd := Selection.Letter.Packet.Sensor.preserving ht m
  have hl : shrink Δ m ∘ D Δ m = id := by
    funext ω
    have hw : 0 < (width m:ℝ) := Nat.cast_pos.mpr (width_pos m)
    have hb : (width m:ℝ)^3 / (width m:ℝ)^Δ ≠ 0 :=
      div_ne_zero (pow_ne_zero _ hw.ne') (Real.rpow_pos_of_pos hw Δ).ne'
    apply ContinuousLinearMap.ext
    intro f
    have hf : Dilation.pull (wide m) (Dilation.pull (reciprocalWidth m) f) = f := by
      apply SchwartzMap.ext
      intro x
      change f ((width m:ℝ)⁻¹ • (width m:ℝ) • x) = _
      rw [inv_smul_smul₀ hw.ne']
    change ((width m:ℝ)^3 / (width m:ℝ)^Δ)⁻¹ • (((width m:ℝ)^3 / (width m:ℝ)^Δ) • ω (Dilation.pull (wide m) (Dilation.pull (reciprocalWidth m) f))) = _
    rw [hf,inv_smul_smul₀ hb,id_eq]
  refine ⟨measurable_shrink Δ m,?_⟩
  exact (congrArg (Measure.map (shrink Δ m)) hd.map_eq.symm).trans
    ((Measure.map_map (measurable_shrink Δ m) hd.measurable).trans (by rw [hl,Measure.map_id]))

end Reading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
