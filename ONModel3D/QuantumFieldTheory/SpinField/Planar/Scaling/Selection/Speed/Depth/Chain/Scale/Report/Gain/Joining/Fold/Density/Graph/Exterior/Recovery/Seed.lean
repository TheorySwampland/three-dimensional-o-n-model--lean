module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Recovery.Reader
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Reader
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Range.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Column.Permit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single available level at the origin suffices to initialize the exterior reader. The normalization is inherited from the full physical word and is not inferred from its constant coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery

open Filter Finset Network Critical WordJet
open Network.Flow (Frame Wide Tuning Fit Sphere)
open Network.Flow.Mark (Space Book)
open Selection.Path.Series (Family)
open Meet.Resolvent (Sequence)
open Reconcile.Endpoint (length)
open Meet (window depth PositiveScale)
open QFTInfra.Foundation (Point radius)
open Real (exp)
open scoped Classical Topology

variable {κ X : Type} [Fintype κ] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {p : Family ℕ X (Table.Map F.Tone)}
    {l : Filter ℕ} {w : ℕ → ℝ} {o : F.Tables} {u : Wide} {b : Book κ}
    {s j k m B : ℕ} {C : ℝ} {x : X}

set_option maxHeartbeats 2000000
set_option maxRecDepth 5600
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024

open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)

omit [Fintype κ] in
theorem seed_level {a : Type} [Fintype a] {p N J B : ℕ} {h : Reference.Channel (width p) a}
    {R₀ ρ : Spacing} {ε : ℝ}
    (hv : Relay.Trace.Range.Available h N J B R₀ ρ F b ε)
    (hj : 6 ≤ J) (hp : (J:ℝ)^(4*N+8) ≤ (width p:ℝ)^J) :
    ∃ r : Spacing, (J:ℝ)^(4*N+8) ≤ r.val ∧ (B:ℝ)^0*r.val ≤ (width p:ℝ)^J ∧
      Relay.Layout.Context h N J B 0 0 R₀ ρ F b ε r := by
  let r : Spacing := ⟨(width p:ℝ)^J,pow_pos (Nat.cast_pos.mpr (width_pos p)) _⟩
  refine ⟨r,hp,by rw [pow_zero,one_mul],hv hp ?_ ?_⟩
  · rw [Relay.Layout.level_zero]
  rw [Relay.Layout.level_zero,norm_zero,zero_add,Relay.Layout.size]
  push_cast
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj : (6:ℝ) ≤ J) r.property.le

theorem seed_reader {Ω : Type} [Fintype Ω] {Q : TreeJet.Model Ω}
    {Y : Flow.Mark.Leg → Ω → Direction} (hQ : Q.law 1 = 1)
    {A ε d Z : ℝ} {P : ℕ} {q : Point 2} {t₀ : F.Tone}
    (ha : (((1+F.long)*(B+1):ℕ):ℝ) * window w s ≤ A)
    (hp : 2*length F ≤ P) (hc : C*A ≤ Z)
    (h : Measure.Applied w b (Limb.reader Q Y) o u R p s x k m t₀ ε j q d Z P) :
    Nonempty (Reader w b o u R p s j k m B C x) := by
  refine ⟨Limb.reader Q Y,?_,t₀,Limb.origin t₀,A,ha,?_,P,hp,m,le_rfl,ε,q,d,Z,hc,h⟩
  · rw [Limb.reader_apply,map_one,hQ]
  rw [sub_self,Network.Mobius.Table.radius_zero]
  exact (Real.exp_pos _).le

omit [Fintype κ] in
theorem size_window (t : F.Tone) (B : ℕ) (C : ℝ) :
    ∃ E ≥ (0:ℝ), ∀ W ≥ (1:ℝ), F.size t ≤ E * W ∧
      C * ((((1+F.long)*(B+1):ℕ):ℝ) * W) ≤ E * W := by
  let b : ℝ := ((1+F.long)*(B+1):ℕ)
  let Z := max 0 (max (F.size t) (C*b))
  have hz : 0 ≤ Z := le_max_left ..
  refine ⟨Z,hz,fun W hW => ?_⟩
  refine ⟨((le_max_left _ _).trans (le_max_right _ _)).trans
    (le_mul_of_one_le_right hz hW),?_⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
    (zero_le_one.trans hW)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery
end
