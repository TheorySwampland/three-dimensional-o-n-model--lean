module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Resolve.Equation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Resolve.System
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Resolve.Solve

/-! Solve both recentered half-lines as bounded arrays before contracting with the graph readings. The analytic functions are evaluated on one underlying input table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Resolve

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move Secant
open Lag.Ordinary (Encodes)
open scoped Topology


variable {X G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X} {k : ℕ} {θ : ℝ}


local notation "Op" => G →L[ℝ] G
local notation "Col" => Flow.Column X G
local notation "Line" => Flow.Seq (Flow.Column X G)

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5400

variable [CompleteSpace G] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p : Family ℕ X V} {o : V} {W : V → (G →L[ℝ] G)}
    {M : Family ℕ X (G →L[ℝ] G)}
    {P : Family ℕ X (Flow.Seq (Flow.Column X G))}
    {D : ℕ → Family ℕ X (Flow.Column X G)} {R : Family ℕ X (Flow.Column X G)}
    (h : Price θ k) (hw : PositiveScale l w) (hp : BoundedCoeff l p)
    (ho : Tendsto (fun s => origin (p s)) l (𝓝 o))
    (hW : AnalyticAt ℝ W o) (h₁ : W o = 1) (hM : Evaluates l w p W M)
    (hP : Encodes k D P) (hB : BoundedCoeff l P)
    (h₀ : Close l w (D 0) R) (hR : BoundedCoeff l R)

include h hw hp ho hW h₁ hM hP hB h₀ hR


theorem positive
    (hm : Modulo l w v (Move.read (Fold.advance k) P) (Series.product (act X) M P)) :
    ∃ Q : Family ℕ X ((Col) →L[ℝ] Line),
      Evaluates l w p (fun z => forward X θ (W z)) Q ∧
      Modulo l w v (Move.read (scale h) P) (Series.apply Q R) := by
  have hu := (upper_analytic (X := X) (G := G) θ).comp_of_eq hW h₁
  have hl := (forward_analytic (X := X) (G := G) h.small).comp_of_eq hW h₁
  have ht : Tendsto W (𝓝 o) (𝓝 1) := h₁ ▸ hW.continuousAt.tendsto
  have hi : ∀ᶠ z in 𝓝 o, IsUnit (upper X θ (W z)) :=
    (ht.eventually (valid (X := X) h.small)).mono fun _ hz => hz.2.1
  obtain ⟨q,hq⟩ := hl
  have he := Evaluates.field hq hp ho hw.zero
  have ha := image (act (G := G) X) hM
  have hs := difference (Evaluates.constant (ContinuousLinearMap.id ℝ (Line)))
    ((Evaluates.constant (push θ)).compose ha hw.zero)
  refine ⟨_,he,?_⟩
  exact solve hw hp ho hu hi (hi.mono fun _ hz => upper_forward hz) hs
    (Evaluates.constant Fold.inject) he (bounded_linear (scale h) hB) hR
    (positive_equation h hw hP h₀ hm)

theorem negative
    (hm : Modulo l w v P (Series.product (act X) M (Move.read (Fold.advance k) P))) :
    ∃ Q : Family ℕ X ((Col) →L[ℝ] Line),
      Evaluates l w p (fun z => backward X θ (W z)) Q ∧
      Modulo l w v (Move.read (scale h) P) (Series.apply Q R) := by
  have hu := (lower_analytic (X := X) (G := G) θ).comp_of_eq hW h₁
  have hl := (backward_analytic (X := X) (G := G) h.small).comp_of_eq hW h₁
  have ht : Tendsto W (𝓝 o) (𝓝 1) := h₁ ▸ hW.continuousAt.tendsto
  have hi : ∀ᶠ z in 𝓝 o, IsUnit (lower X θ (W z)) :=
    (ht.eventually (valid (X := X) h.small)).mono fun _ hz => hz.2.2
  obtain ⟨q,hq⟩ := hl
  have he := Evaluates.field hq hp ho hw.zero
  have ha := image (act (G := G) X) hM
  have hs := difference ha (Evaluates.constant (push θ))
  have hd := ha.compose (Evaluates.constant (Fold.inject (E := Col))) hw.zero
  refine ⟨_,he,?_⟩
  exact solve hw hp ho hu hi (hi.mono fun _ hz => lower_backward hz) hs hd he
    (bounded_linear (scale h) hB) hR (negative_equation h hw hP h₀ hM.bounded hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Resolve
end
