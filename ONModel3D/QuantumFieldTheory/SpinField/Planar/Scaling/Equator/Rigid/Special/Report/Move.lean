module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Shift

/-! Translate every local signal and velocity before the posterior integral. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report

open Critical Critical.Interaction MeasureTheory QFTInfra.Foundation Stress
open QFTInfra.Field.CorrelationFunction
open Selection.Letter.Packet.Field.Radial
open Stress.Shear.Net.Law
open StatisticalMechanics.PhaseDiagram
open Selection.Letter.Packet.Field.Annulus (move_preserving move moveEquiv)
open Stress.Fixed.Construction.Mesh

variable {Q : FieldLaw 2} {Δ : ℝ} {N : MomentFamily 2} {J : JointDistribution 2 (Fin 2)}
    (s : System Q Δ) (hw : Reconstructs (normalizedLaw Q) N J)
    (hd : Scales (normalizedLaw Q) Δ)
    (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))
    {M : ℝ} (hM : 1 ≤ M) (a : Spacing)

private theorem frame_id (b c : Chain.Label) :
    frame 1 b c = if c = b then 1 else 0 := by
  simp [frame,Matrix.one_apply,Prod.ext_iff,ite_and,eq_comm (a := c.1)]

private theorem shift_sample (g : SpinGroup 3) (u : ℝ) (b : Option Chain.Label)
    (p : Point 2) (x : Point 2) (j : Fin 2) (ω : Field 2) :
    move x ω (componentTest (N := 2) j (Sensor.sample W k hk g u b Δ a p)) =
      ω (componentTest (N := 2) j (Sensor.sample W k hk g u b Δ a (x+p))) := by
  refine congrArg ω ?_
  apply SchwartzMap.ext
  intro y
  change componentTest (N := 2) j (Sensor.sample W k hk g u b Δ a p) (y - x) = _
  erw [componentTest_apply, componentTest_apply, Sensor.sample_apply, Sensor.sample_apply,
    sub_add_eq_sub_sub]

include hw hd hM in
theorem move (x : Point 2) (i j : Fin 3) :
    Interior.shift s x (tensor (normalizedLaw Q) W H k hk M Δ a 0 i j) =
      tensor (normalizedLaw Q) W H k hk M Δ a x i j := by
  let D := Sensor.table W H k hk M Δ a 0
  let E := Sensor.table W H k hk M Δ a x
  let P := (Grid.Net.law H).toMeasure
  have h₀ := Sensor.design W H k hk a 0 hM s.regular hw hd
  have hx := Sensor.design W H k hk a x hM s.regular hw hd
  obtain ⟨_,h₁⟩ := h₀.affine_plan (Grid.entry i j)
  obtain ⟨_,h₂⟩ := hx.affine_plan (Grid.entry i j)
  have hθ : MeasurePreserving (moveEquiv x) (normalizedLaw Q).toMeasure
      (normalizedLaw Q).toMeasure := move_preserving s.normalized x
  have hτ : MeasurePreserving (MeasurableEquiv.refl _) P P := MeasurePreserving.id P
  refine plan_map h₁ h₂ s.regular hτ hθ ?_ (Sensor.intensity k a)
  intro z ω
  have hs (l j ω) : (D z).S (l,j) (moveEquiv x ω) = (E z).S (l,j) ω := by
    simp only [D,E, Sensor.table, Table.S, Table.scalar, Sensor.position, zero_add]
    exact shift_sample W k hk a _ _ _ _ x j ω
  have hv (l b j ω) : (D z).V l b j (moveEquiv x ω) =
      ∑ c, frame 1 b c * (E z).V l c j ω := by
    simp only [frame_id, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [D,E, Sensor.table, Table.V, Table.scalar, Sensor.position, zero_add]
    exact shift_sample W k hk a _ _ _ _ x j ω
  have he := root_frame (Q := 1) (by simp) (T := D z) (U := E z) rfl
    (fun l => by rw [Matrix.one_mulVec]; rfl) hθ hs hv (h₀.valid z) (hx.valid z)
    (Grid.entry i j) M ω
  rw [one_mul, Matrix.transpose_one, mul_one] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report
