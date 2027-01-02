module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Price.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Gram.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Wrap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Region

/-! The actual table gives access to every label in the chosen
window. For an empty word use its mass, without introducing a tone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb.Match

open Network Network.Flow WordJet
open Flow.Mark (Book Space)
open QFTInfra.Foundation (Point)
open Graph.Measure (Applied Old)
open Exterior.Measured (state_one)
open Exterior.Measured.Gram (localize)
open Meet.Resolvent (Sequence)
open scoped Classical

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Frame κ} {b : Book κ}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℕ → ℝ} {o : F.Tables} {u : Wide}
    {R : Selection.Path.Series.Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {p : Selection.Path.Series.Family ℕ X (Table.Map F.Tone)}
    {L : Space Direction →ₗ[Direction] Direction} {t₀ : F.Tone}
    {s j n k M P : ℕ} {x : X} {y : Point 2} {d B ε : ℝ}
    (h : Applied w b L o u R p s x k M t₀ ε j y d B P)
    (hL : L 1 = 1) (hf : Fit F) (hw : 0 ≤ w s) (hn : k ≤ n)

include h hL hf hw hn

theorem ordinary :
    Access t₀ b L (Old b t₀ ε j y d) P 0 0 B k (w s^M) (Read.word o u R p s n x 0) := by
  intro v hv
  by_cases he : v.1 = 0
  · refine ⟨L,fun _ _ _ _ => rfl,?_⟩
    rw [Read.empty o u R p s n x 0 he,Flow.Joint.Density.vacant_eq he,observation,
      state_one b _ _ hf,hL,map_one,sub_self,map_zero]
    exact pow_nonneg hw _
  obtain ⟨t,ht⟩ := hv he
  obtain ⟨L',ha,hr⟩ := h.ordinary v t ht
  exact ⟨L',ha,hr n hn⟩

theorem relative (z : Point 2) (a : ℤ) :
    Access t₀ b (localize L (z,F.tone a)) (fun _ => False) P z a B k (w s^M)
      (Read.word o u R p s n x a) := by
  intro v hv
  by_cases he : v.1 = 0
  · refine ⟨localize L (z,F.tone a),fun _ _ _ _ => rfl,?_⟩
    rw [Read.empty o u R p s n x a he,Flow.Joint.Density.vacant_eq he,observation,
      state_one b _ _ hf,Exterior.Measured.Gram.localize_apply,map_one,hL,map_one,sub_self,map_zero]
    exact pow_nonneg hw _
  obtain ⟨t,ht⟩ := hv he
  obtain ⟨L',ha,hr⟩ := h.moved v t z a ht
  exact ⟨L',ha,hr n hn⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb.Match
end
