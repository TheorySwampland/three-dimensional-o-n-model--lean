module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Align.Prior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Align.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry.Length

/-! A single depth constraint supplies the shifted position tests,
the preceding ordinary scale and the uniform cardinality bound.
The list need not have bounded length independent of the graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align

open Critical Network TreeJet Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready)
open Survey (Index)
open Contact (marks Words)
open Reconcile.Transport (Position)
open scoped Classical

variable {κ A : Type} [Fintype κ] [Fintype A] {F : Flow.Frame κ} {m g : ℕ}
    {K : Channel (width m) A} {ε : ℝ} {ρ : Spacing}

theorem entry_at (b : Book κ) (hm : F.period = (width m:ℝ)) (hA : 1 ≤ F.protect)
    (hc : Meet.Mixing.Interior K) (hb : b.unit.val ≤ 1)
    (hg : 0 < g) (hε : 16 ≤ (g:ℝ)*ε) (hρ : 2*ρ.val ≤ ε) (hr : ρ.val ≤ 1) :
    ∃ C ≥ (1:ℝ), ∀ t : F.Tone, ∀ j, Meet.Weight.start C (F.size t) ≤ j-1 →
      ∀ u, Ready ε t j u → Ready ε t (j-1) u ∧ (u.card:ℝ) ≤ C * F.size t ∧
        ∀ v, List.Forall₂ Nearby (marks b t j u) v → Position K g j ρ (marks b t j u) v := by
  have he := (mul_pos (by norm_num : (0:ℝ) < 2) ρ.property).trans_le hρ
  obtain ⟨C,hC,h₁⟩ := reserve b hm hA hc hb hg hε hρ hr
  obtain ⟨D,_,h₂⟩ := previous F
  obtain ⟨L,_,h₃⟩ := Magnetic.Word.Geometry.length he F
  let E := max C (max D L)
  have hE : 1 ≤ E := hC.trans (le_max_left _ _)
  refine ⟨E,hE,fun t j hj u hu => ?_⟩
  have ht := F.size_nonneg t
  have hs : (u.card:ℝ) ≤ E * F.size t :=
    (h₃ t _ _ hu).trans (mul_le_mul_of_nonneg_right
      ((le_max_right D L).trans (le_max_right C _)) ht)
  have hl : u.card ≤ j-1 := by
    apply (Nat.cast_le (α := ℝ)).mp
    exact hs.trans ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (zero_le_one.trans hE)).trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr hj)))
  exact ⟨h₂ t j ((Layer.later ht ((le_max_left D L).trans (le_max_right C _))).trans hj) hu hl,
    hs,h₁ t j ((Layer.later ht (le_max_left C _)).trans (hj.trans (Nat.sub_le _ _))) u hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align
end
