module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Pool
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Plain

/-! Wrapping a chart graph in one physical chain applies its exact
native packet, even when its descendants have different chart poles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Patch

open Finset Network Network.Flow Network.Flow.Mark
open Critical (Spacing)
open Mixed (Graph)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ} {M : Model F} {g f O : Graph}
    {U w : Atlas.Space} {t ρ α : Spacing} {K : ℝ} {n : ℕ}

namespace Cut

variable (b : Book κ) (L : Mark.Space ℝ →ₗ[ℝ] ℝ)
    (D : Module.End ℝ (κ → ℝ))

theorem ordinary (hf : Fit F) (hw : Legal F.protect F.ratio.val (g.place w).2)
    (hp : Plain g.word) :
    g.state w b L D F = Mark.word ℝ (g.place w) := by
  have he := Tree.evaluates_plain (R := fun a x => token ℝ a.pin*x)
    hf.one F.ratio_ge (g.preserves w hp) hw (fun _ => mul_one _)
  refine ((g.evaluates w b L D F hf hw).congr ?_).unique he hf.one F.ratio_ge
  intro a ha x
  obtain ⟨i,rfl⟩ := Tree.mem_nodes.mp ha
  refine (label b L D hf hw i x).trans ?_
  have hh := hp i
  change _ = token ℝ (Mixed.item (g.pole i) w (g.word.2 i)).pin*x
  cases hi : g.word.2 i with
  | inl y => rfl
  | inr y => rw [hi] at hh; exact (Nat.succ_ne_zero _ hh).elim

open Arm (grow shell Anchor)

theorem grow_nodes (z : Anchor U) (g : Graph) (α : Spacing) (n : ℕ) (w : Atlas.Space) :
    Tree.nodes ((grow U z α (n+1) g).place w) =
      {Mixed.item z.pole w (shell z.center α n)} ∪ Tree.nodes (g.place w) := by
  ext i
  rw [Tree.mem_nodes,mem_union,mem_singleton,Tree.mem_nodes]
  constructor
  · rintro ⟨j,rfl⟩
    change Fin (g.word.1+1) at j
    cases j using Fin.cases with
    | zero => exact Or.inl rfl
    | succ j => exact Or.inr ⟨j,rfl⟩
  rintro (rfl|⟨j,rfl⟩)
  · exact ⟨(0 : Fin (g.word.1+1)),rfl⟩
  exact ⟨j.succ,rfl⟩

theorem surround (z : Anchor U) (hf : Fit F)
    (hg : Legal F.protect F.ratio.val (g.place w).2)
    (hh : Legal F.protect F.ratio.val ((grow U z α (n+1) g).place w).2)
    (hi : ∀ i, Within F.protect F.ratio.val ((g.place w).2 i)
      (Mixed.item z.pole w (shell z.center α n))) :
    (grow U z α (n+1) g).state w b L D F =
      Mixed.chain b L D F.ratio w z.pole (z.center,α) (g.state w b L D F) (n+1) := by
  have he : Part g (grow U z α (n+1) g) := fun i => ⟨i.succ,rfl,rfl⟩
  have hx := part_rule b L D hf hg hh he
  have hy := (grow U z α (n+1) g).evaluates w b L D F hf hh
  rw [grow_nodes] at hy
  have hu := label b L D hf hh (i := (0 : Fin (g.word.1+1))) (g.state w b L D F)
  refine (Tree.wrapped hf.one F.ratio_ge ?_ hx hy).trans hu
  intro i h
  obtain ⟨j,rfl⟩ := Tree.mem_nodes.mp h
  exact hi j

end Cut

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Patch
end
