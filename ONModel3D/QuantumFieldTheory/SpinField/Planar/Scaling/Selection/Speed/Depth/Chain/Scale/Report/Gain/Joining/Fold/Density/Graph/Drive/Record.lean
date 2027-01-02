module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Evaluation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Output

/-! A measured response is evaluated on the same initial column. Addition, a bounded linear readout and left multiplication by a measured ordinary table preserve the same drift ideal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Drive

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Filter Meet Selection.Path Selection.Path.Series Move
open scoped Topology

variable {X E V H G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X} {q : Family ℕ X E}
    {R : Family ℕ X G} {z₀ : E}
    {A B : E → G →L[ℝ] V} {C : E → V →L[ℝ] H}
    {a b : Family ℕ X V} {c : Family ℕ X (V →L[ℝ] H)}

structure Record (l : Filter ℕ) (w : ℕ → ℝ) (v : Family ℕ X X) (q : Family ℕ X E)
    (R : Family ℕ X G) (A : E → G →L[ℝ] V) (a : Family ℕ X V) : Prop where
  bounded : BoundedCoeff l a
  expression : ∃ Z, Evaluates l w q A Z ∧ Modulo l w v a (Series.apply Z R)

theorem Record.add (ha : Record l w v q R A a) (hb : Record l w v q R B b) :
    Record l w v q R (fun z => A z + B z) (a+b) := by
  obtain ⟨Z,hZ,h₁⟩ := ha.expression
  obtain ⟨U,hU,h₂⟩ := hb.expression
  exact ⟨bounded_add ha.bounded hb.bounded,_,hZ.add hU,
    (h₁.add h₂).trans ((Series.apply_add Z U R).modulo v)⟩

theorem Record.read (ha : Record l w v q R A a) (hw : PositiveScale l w)
    (L : V →L[ℝ] H) :
    Record l w v q R (fun z => L.comp (A z)) (Move.read L a) := by
  obtain ⟨Z,hZ,h₁⟩ := ha.expression
  have h₂ := read_modulo L hw h₁
  refine ⟨bounded_linear L ha.bounded,_,(Evaluates.constant L).compose hZ hw.zero,
    h₂.trans ?_⟩
  exact (((fixed_action L (Series.apply Z R)).symm.trans
    (Series.chain_apply _ _ _).symm).modulo v)

theorem Record.action (ha : Record l w v q R A a) (hw : PositiveScale l w)
    (hc : BoundedCoeff l c) {Z : Family ℕ X (V →L[ℝ] H)}
    (hZ : Evaluates l w q C Z) (hm : Modulo l w v c Z) :
    Record l w v q R (fun z => (C z).comp (A z)) (Series.apply c a) := by
  obtain ⟨U,hU,h₁⟩ := ha.expression
  refine ⟨Series.bounded _ hc ha.bounded,_,hZ.compose hU hw.zero,?_⟩
  exact (hm.left _ ha.bounded).trans ((h₁.right _ hZ.bounded).trans
    ((Series.chain_apply Z U R).symm.modulo v))

theorem Record.product {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {u h : Family ℕ X P} {W : E → P}
    (ha : Record l w v q R A a) (L : P →L[ℝ] V →L[ℝ] H)
    (hw : PositiveScale l w) (hu : BoundedCoeff l u) (hh : Evaluates l w q W h)
    (hm : Modulo l w v u h) :
    Record l w v q R (fun z => (L (W z)).comp (A z)) (Series.product L u a) := by
  have h₁ := ha.action hw (bounded_linear L hu) (Line.linear L hh) (read_modulo L hw hm)
  have h₂ : Close l w (Series.product L u a) (Series.apply (Move.read L u) a) := by
    refine Close.of_diag fun s n x => ?_
    rw [Series.diag,Series.apply,Series.diag]
    rfl
  obtain ⟨Z,hZ,h₃⟩ := h₁.expression
  exact ⟨Series.bounded L hu ha.bounded,Z,hZ,(h₂.modulo v).trans h₃⟩

theorem Record.change (ha : Record l w v q R A a) (hw : PositiveScale l w)
    (hp : BoundedCoeff l q) (ho : Tendsto (fun s => origin (q s)) l (𝓝 z₀))
    (hR : BoundedCoeff l R) (he : A =ᶠ[𝓝 z₀] B)
    {Z : Family ℕ X (G →L[ℝ] V)} (hZ : Evaluates l w q B Z) :
    Modulo l w v a (Series.apply Z R) := by
  obtain ⟨U,hU,h₁⟩ := ha.expression
  exact h₁.trans (((hU.close hZ hp ho hw he).left _ hR).modulo v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Drive
end
