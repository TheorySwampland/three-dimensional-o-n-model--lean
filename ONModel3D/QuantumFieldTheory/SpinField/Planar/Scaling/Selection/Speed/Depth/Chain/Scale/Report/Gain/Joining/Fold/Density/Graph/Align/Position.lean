module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Align.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Align.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Transport.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Annulus.Margin

/-! Every nearby list is admissible with the original shell
thickness, including the gap needed to keep the fields disjoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align

open Critical Network TreeJet Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready)
open TreeJet.Layout (diameter Placed)
open Survey (Index)
open Contact (marks Words)
open Reconcile.Transport (Position)
open scoped Classical

set_option maxHeartbeats 750000

variable {κ A : Type} [Fintype A] {F : Flow.Frame κ} {b : Book κ} {m g j : ℕ} {t : F.Tone}
    {K : Channel (width m) A} {w : Words t} {ε : ℝ} {v : List Signal.Mark} {ρ : Spacing}


theorem position (h : List.Forall₂ Nearby (marks b t j w) v) (hw : Ready ε t j w)
    (hm : F.period = (width m:ℝ)) (hA : 1 ≤ F.protect)
    (hb : b.unit.val ≤ 1) (hε : 16 ≤ (g:ℝ)*ε) (hρ : 2*ρ.val ≤ ε)
    (hp : Expense.Record K g j (marks b t j w))
    (hz : ∀ i : Index (marks b t j w), Placed m 1 j (diameter ρ ((marks b t j w).get i)) ((marks b t j w).get i).1) :
    Position K g j ρ (marks b t j w) v := by
  have hs := placed h hw hm hA hp.large hp.upper hz
  refine ⟨h,record h hw hm hA hb hε hp,hs,?_,fun i => Exchange.floored (hs i),?_⟩
  · intro i
    exact (add_le_add_right (mul_le_mul_of_nonneg_right
      (by norm_num : (2:ℝ) ≤ 6) (Nat.cast_nonneg (width m))) _).trans
        (space h hw hm hA hp.large hp.upper i)
  intro i l hil
  exact gap (at_point h hw i) (at_point h hw l)
    (hw.safe.allowed _ (Target.atom_mem _)) (hw.safe.allowed _ (Target.atom_mem _))
    (apart h hw hil) hb hρ (hs i) (hs l)

theorem reserve (b : Book κ) (hm : F.period = (width m:ℝ)) (hA : 1 ≤ F.protect)
    (hc : Meet.Mixing.Interior K) (hb : b.unit.val ≤ 1)
    (hg : 0 < g) (hε : 16 ≤ (g:ℝ)*ε) (hρ : 2*ρ.val ≤ ε) (hr : ρ.val ≤ 1) :
    ∃ C ≥ (1:ℝ), ∀ t : F.Tone, ∀ j ≥ Meet.Weight.start C (F.size t),
      ∀ u, Ready ε t j u → ∀ v, List.Forall₂ Nearby (marks b t j u) v →
        Position K g j ρ (marks b t j u) v := by
  have he := (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ρ.property.le).trans hρ
  obtain ⟨C,hC,h₁⟩ := Expense.record b hm hc hb he hg hε
  obtain ⟨D,_,h₂⟩ := Layout.schedule (N := 1) le_rfl hm hr hr hb
  refine ⟨max C D,hC.trans (le_max_left _ _),fun t j hj u hu v hv => ?_⟩
  have h₃ := h₁ t j ((Layer.later (F.size_nonneg t) (le_max_left C D)).trans hj) u hu
  have h₄ := h₂ t j ((Layer.later (F.size_nonneg t) (le_max_right C D)).trans hj)
  exact position hv hu hm hA hb hε hρ h₃ (h₄.indexed hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align
end
