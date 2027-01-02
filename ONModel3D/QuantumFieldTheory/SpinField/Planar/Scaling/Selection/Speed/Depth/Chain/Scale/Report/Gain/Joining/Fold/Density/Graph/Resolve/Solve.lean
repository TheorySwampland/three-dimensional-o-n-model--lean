module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Cancel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Compose

/-! An analytic operator equation with a bounded inverse near the base has a unique solution modulo the same measured drift. The unknown can take values in an infinite sequence space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Resolve

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move Secant
open scoped Topology


variable {X E Y V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X}
    {p : Family ℕ X V} {o : V}

theorem difference {A B : V → E} {a b : Family ℕ X E}
    (ha : Evaluates l w p A a) (hb : Evaluates l w p B b) :
    Evaluates l w p (fun z => A z - B z) (a-b) := by
  refine ⟨bounded_sub ha.bounded hb.bounded,fun y hy => ?_⟩
  change Agree _ _ (values (a ∘ Prod.fst - b ∘ Prod.fst) (fun _ => y)) _
  rw [values_sub]
  exact (ha.value y hy).sub (hb.value y hy)

theorem image {A : V → E} {a : Family ℕ X E} (L : E →L[ℝ] Y)
    (ha : Evaluates l w p A a) : Evaluates l w p (fun z => L (A z)) (Move.read L a) := by
  refine ⟨bounded_linear L ha.bounded,fun y hy => ?_⟩
  have he := (ha.value y hy).linear L
  intro N
  filter_upwards [he N] with m hm
  refine hm.congr_left fun z => ?_
  change _ = jet (fun i => L.compFormalMultilinearSeries ((a ∘ Prod.fst) i)) m y z - _
  rw [Secant.linear_jet]
  rfl

variable [CompleteSpace E] {S : V → E →L[ℝ] E} {J L : V → Y →L[ℝ] E}
    {A : Family ℕ X (E →L[ℝ] E)} {D Q : Family ℕ X (Y →L[ℝ] E)}
    {P : Family ℕ X E} {R : Family ℕ X Y}

theorem solve (hw : PositiveScale l w) (hp : BoundedCoeff l p)
    (ho : Tendsto (fun s => origin (p s)) l (𝓝 o))
    (hs : AnalyticAt ℝ S o) (hi : ∀ᶠ z in 𝓝 o, IsUnit (S z))
    (he : ∀ᶠ z in 𝓝 o, (S z).comp (L z) = J z)
    (hA : Evaluates l w p S A) (hD : Evaluates l w p J D)
    (hQ : Evaluates l w p L Q) (hP : BoundedCoeff l P) (hR : BoundedCoeff l R)
    (hm : Modulo l w v (Series.apply A P) (Series.apply D R)) :
    Modulo l w v P (Series.apply Q R) := by
  have hc := (hA.compose hQ hw.zero).close hD hp ho hw he
  have ha : Close l w (Series.apply D R) (Series.apply A (Series.apply Q R)) :=
    (hc.symm.left _ hR).trans (chain_apply A Q R)
  exact cancel_evaluation hw hp ho hs hi hA hP (Secant.apply_bounded hQ.bounded hR)
    (hm.trans (ha.modulo v))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Resolve
end
