module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Resolve.Join
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Resolve.Solve

/-! Combine a measured operator with a fixed additive term on one density table. The two terms are compared before applying the common input column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge

open Filter Network Resolve
open scoped Topology Classical

variable {X D V E I G U : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup I] [NormedSpace ℝ I]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup U] [NormedSpace ℝ U]

set_option maxHeartbeats 3200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2048


open Meet Selection.Path Selection.Path.Series Move Secant

variable {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X}
    {q : Family ℕ X U} {o : U}
    {a : U → I} {b : U → D →L[ℝ] E} {c : U → D →L[ℝ] V}
    {A Z : Family ℕ X I} {Y : Family ℕ X E} {R : Family ℕ X D}
    {B : Family ℕ X (D →L[ℝ] E)} {C : Family ℕ X (D →L[ℝ] V)}

def merged (L : I →L[ℝ] E →L[ℝ] V) (M : E →L[ℝ] V)
    (A : Family ℕ X I) (Y : Family ℕ X E) :=
  Series.product L A Y + Move.read M Y

theorem merge_bound (L : I →L[ℝ] E →L[ℝ] V) (M : E →L[ℝ] V)
    (ha : BoundedCoeff l A) (hy : BoundedCoeff l Y) :
    BoundedCoeff l (merged L M A Y) :=
  bounded_add (Series.bounded L ha hy) (bounded_linear M hy)

theorem merge_apply (L : I →L[ℝ] E →L[ℝ] V) (M : E →L[ℝ] V)
    (hy : BoundedCoeff l Y) (hm : Modulo l w v A Z) :
    Modulo l w v (merged L M A Y) (Series.apply (Move.read L Z + fixed X M) Y) := by
  have hi : Close l w (Series.product L Z Y) (Series.apply (Move.read L Z) Y) := by
    refine Close.of_diag fun s n x => ?_
    simp only [Series.apply,Series.diag]
    rfl
  have h₁ : Modulo l w v (merged L M A Y) (merged L M Z Y) :=
    (hm.left L hy).add (Modulo.refl v (Move.read M Y))
  have h₂ : Close l w (merged L M Z Y)
      (Series.apply (Move.read L Z) Y + Series.apply (fixed X M) Y) :=
    hi.add (fixed_action M Y).symm
  exact h₁.trans ((h₂.trans (apply_add _ _ _)).modulo v)

theorem projected (hw : PositiveScale l w) (hq : BoundedCoeff l q)
    (ho : Tendsto (fun s => origin (q s)) l (𝓝 o))
    {P : Family ℕ X (E →L[ℝ] V)} {p : U → E →L[ℝ] V}
    (hp : Evaluates l w q p P) (hb : Evaluates l w q b B)
    (hc : Evaluates l w q c C) (hr : BoundedCoeff l R)
    (hn : Modulo l w v Y (Series.apply B R))
    (he : ∀ᶠ x in 𝓝 o, (p x).comp (b x) = c x) :
    Modulo l w v (Series.apply P Y) (Series.apply C R) := by
  have h₂ : Modulo l w v (Series.apply P Y) (Series.apply P (Series.apply B R)) :=
    hn.right (u := P) (ContinuousLinearMap.id ℝ (E →L[ℝ] V)) hp.bounded
  have hh := (hp.compose hb hw.zero).close hc hq ho hw he
  have h₃ : Close l w (Series.apply P (Series.apply B R)) (Series.apply C R) :=
    (chain_apply P B R).symm.trans (hh.left (u := R) (ContinuousLinearMap.id ℝ (D →L[ℝ] V)) hr)
  exact h₂.trans (h₃.modulo v)

theorem projection (hw : PositiveScale l w) (hq : BoundedCoeff l q)
    (ho : Tendsto (fun s => origin (q s)) l (𝓝 o))
    (L : I →L[ℝ] E →L[ℝ] V) (M : E →L[ℝ] V)
    (hz : Evaluates l w q a Z) (hb : Evaluates l w q b B)
    (hc : Evaluates l w q c C) (hy : BoundedCoeff l Y) (hr : BoundedCoeff l R)
    (hm : Modulo l w v A Z) (hn : Modulo l w v Y (Series.apply B R))
    (he : ∀ᶠ x in 𝓝 o, (L (a x) + M).comp (b x) = c x) :
    Modulo l w v (merged L M A Y) (Series.apply C R) := by
  have hp := (Resolve.image L hz).add (Evaluates.constant M)
  exact (merge_apply L M hy hm).trans (projected hw hq ho hp hb hc hr hn he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge
end
