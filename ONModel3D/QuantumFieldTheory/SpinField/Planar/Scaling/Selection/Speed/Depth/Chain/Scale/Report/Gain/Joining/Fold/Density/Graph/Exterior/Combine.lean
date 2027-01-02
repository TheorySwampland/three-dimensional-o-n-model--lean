module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Discount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Inverse.Resolve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Drive

/-! Evaluate two delayed operators and their constant border on one common input table. Applying a left inverse on synchronized histories then identifies a solution modulo the same moving vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior

open Filter Meet Network Resolve Selection.Path Selection.Path.Series
open Move Secant
open scoped Topology

variable {X H E D : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    {l : Filter ℕ} {w : ℕ → ℝ} {q : Family ℕ X H} {o : H} {v : Family ℕ X X}

set_option maxHeartbeats 2300000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 8192

theorem evaluate_difference {A B : H → E} {a b : Family ℕ X E}
    (hA : Evaluates l w q A a) (hB : Evaluates l w q B b) :
    Evaluates l w q (fun z => A z - B z) (a-b) := by
  refine ⟨bounded_sub hA.bounded hB.bounded,fun y hy => ?_⟩
  change Agree _ _ (values (a ∘ Prod.fst - b ∘ Prod.fst) (fun _ => y)) _
  rw [values_sub]
  exact (hA.value y hy).sub (hB.value y hy)

theorem combine (S : E →L[ℝ] E)
    {A B : H → E →L[ℝ] E} {a b : Family ℕ X (E →L[ℝ] E)}
    (hA : Evaluates l w q A a) (hB : Evaluates l w q B b) :
    Evaluates l w q (fun z => S - A z + B z) (Move.fixed X S - a + b) :=
  (evaluate_difference (Evaluates.constant S) hA).add hB

theorem combine_resolve [CompleteSpace E]
    {U : H → Both E →L[ℝ] Both E} {Z B : H → D →L[ℝ] Both E}
    {u : Family ℕ X (Both E →L[ℝ] Both E)} {J Y : Family ℕ X (Both E)}
    {R : Family ℕ X D}
    (hw : PositiveScale l w) (hq : BoundedCoeff l q)
    (ho : Tendsto (fun j => origin (q j)) l (𝓝 o))
    (hU : AnalyticAt ℝ U o) (hZ : AnalyticAt ℝ Z o)
    (hs : ∀ᶠ x in 𝓝 o, (U x).comp sync = U x)
    (hl : ∃ L : Both E →L[ℝ] Both E, L.comp (U o) = sync)
    (ht : ∀ᶠ x in 𝓝 o, sync.comp (Z x) = Z x)
    (he : ∀ᶠ x in 𝓝 o, (U x).comp (Z x) = B x)
    (hu : Evaluates l w q U u)
    (hR : BoundedCoeff l R) (hY : BoundedCoeff l Y)
    (hm : ∀ s n x, matched (Y s n x))
    (h₁ : Modulo l w v (Series.apply u Y) J)
    (h₂ : ∃ b, Evaluates l w q B b ∧ Modulo l w v J (Series.apply b R)) :
    ∃ z, Evaluates l w q Z z ∧ Modulo l w v Y (Series.apply z R) := by
  obtain ⟨b,hb,hb'⟩ := h₂
  obtain ⟨_,h⟩ := hZ
  have hz := Evaluates.field h hq ho hw.zero
  exact ⟨_,hz,Touch.Inverse.resolve hw hq ho hU hs hl ht he hu hz hb hR hY hm h₁ hb'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end
