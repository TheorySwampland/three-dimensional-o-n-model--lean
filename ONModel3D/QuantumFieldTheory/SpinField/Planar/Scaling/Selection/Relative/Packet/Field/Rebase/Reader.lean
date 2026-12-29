module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.Support.Normed

/-! Changing the magnetic unit does not affect localization, spatial
shifts or signed permutations. The complete finite report is preserved
by the same pushforward as its individual coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open QFTInfra.Foundation Reference MeasureTheory Filter Stress Critical Recovery.Smooth.Exterior
open Recovery.Letter.Restart.Symmetry (Group3)
open Meet.Restart.Tagged
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Equator.Rigid (normalizedLaw)
open scoped Topology

variable {A : Type} [Fintype A] {m : ℕ} {K : Channel (width m) A}
    {Δ a δ : ℝ} {φ : Group3 →* Equiv.Perm A}
    {U W : Reader A} {Q : FieldLaw 2} {c : Spacing}

theorem scale_local {D : Set (Point 2)} (r : ℝ) :
    @Measurable (Field 2) (Field 2) (information D) (information D)
      (fun ω => r • ω) := by
  unfold information
  apply measurable_comap_iff.mpr
  let _ : MeasurableSpace (Field 2) := information D
  exact Measurable.of_eval fun k => measurable_const.mul (evaluate k.property)

theorem scale_action (g : Group3) (r : ℝ) (ω : Field 2) :
    Meet.Restart.Tagged.Omit.transform g (r • ω) = r • Meet.Restart.Tagged.Omit.transform g ω :=
  rfl

theorem scale_child (Δ : ℝ) (m : ℕ) (ω : Field 2) (i : Site) (r : ℝ) :
    child Δ m (r • ω) i = r • child Δ m ω i := by
  apply ContinuousLinearMap.ext
  intro f
  change ((width m:ℝ)^3 / (width m:ℝ)^Δ) * (r * ω _) =
    r * (((width m:ℝ)^3 / (width m:ℝ)^Δ) * ω _)
  exact mul_left_comm _ _ _

def rebase (Q : FieldLaw 2) (c : Spacing) (W : Reader A) : Reader A where
  law ω := W.law ((c.val / gain Q) • ω)
  measurable b := (W.measurable b).comp (continuous_const_smul _).measurable

theorem rebase_law (Q : FieldLaw 2) (c : Spacing) (W : Reader A) (ω : Field 2) :
    (rebase Q c W).law ω = W.law ((c.val / gain Q) • ω) := rfl

theorem rebase_read (Q : FieldLaw 2) (c : Spacing) (W : Reader A) (ω : Field 2) (i : Site) :
    (rebase Q c W).sensor.read ω i = W.sensor.read ((c.val / gain Q) • ω) i := rfl

theorem rebase_step (Q : FieldLaw 2) (c : Spacing) (W : Reader A)
    (Δ : ℝ) (K : Channel (width m) A) (ω : Field 2) :
    (Sensor.step Δ K (rebase Q c W)).law ω =
      (Sensor.step Δ K W).law ((c.val / gain Q) • ω) := by
  simp only [Sensor.step,rebase_read]
  have he (i : Site) : (c.val / gain Q) • child Δ m ω i =
      child Δ m ((c.val / gain Q) • ω) i := (scale_child ..).symm
  change (UniqueCFT.Report.Law.array (fun d : ↥K.cell =>
    W.law ((c.val / gain Q) • child Δ m ω d.val))).bind K.rule = _
  simp only [he]
  rfl

theorem Inside.rebase (Q : FieldLaw 2) (c : Spacing) (hw : Inside W a) :
    Inside (rebase Q c W) a := fun b => (hw b).comp (scale_local _)

theorem Symmetry.Almost.rebase (hg : 0 < gain Q)
    (hw : Symmetry.Almost φ (Q.map fun ω => c.val • ω) W) :
    Symmetry.Almost φ (normalizedLaw Q) (rebase Q c W) := by
  filter_upwards [(Radial.normed_preserves c hg).quasiMeasurePreserving.ae hw] with ω hω
  intro g i b
  rw [rebase_read,rebase_read,← scale_action]
  exact hω g i b

theorem Near.rebase (hg : 0 < gain Q) (hw : Near (Q.map fun ω => c.val • ω) U δ W) :
    Near (normalizedLaw Q) (rebase Q c U) δ (rebase Q c W) := by
  have hm : Measurable (Variation (signed W U)) :=
    Finset.measurable_sum _ fun b _ => ((W.measurable b).sub (U.measurable b)).abs
  exact lt_of_eq_of_lt (Radial.normed_integral c hg hm) hw

theorem Realizes.rebase [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}
    (hg : 0 < gain Q) (hw : Realizes (Q.map fun ω => c.val • ω) Δ K q W a) :
    Realizes (normalizedLaw Q) Δ K q (rebase Q c W) a := by
  refine ⟨hw.room,hw.narrow,hw.margin,hw.inside.rebase Q c,?_,?_,?_⟩
  · obtain ⟨κ,hκ,hp⟩ := hw.positive
    exact ⟨κ,hκ,fun ω => hp ((c.val / gain Q) • ω)⟩
  · filter_upwards [(Radial.normed_preserves c hg).quasiMeasurePreserving.ae hw.fixed] with ω hω
    rw [rebase_step]
    exact hω
  rw [← hw.draw]
  apply entries_injective
  funext V x
  rw [Sensor.draw_entries,Sensor.draw_entries]
  simp only [rebase_read]
  exact Radial.normed_integral c hg
    (Finset.measurable_prod _ fun i _ => W.sensor.measurable i.val (x i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
