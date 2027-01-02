module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Frozen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Resolve.Solve

/-! Apply the quotient relation for the whole measured table to a bounded history, including the change of discount required by the two moving factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior

open Filter Finset Network Resolve Meet Selection.Path Selection.Path.Series
open Move Secant
open Shell (jump)
open PowerSeries (coeff)
open scoped Classical Topology

variable {X D E P : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace P] {γ η ρ σ : ℝ} {k d : ℕ} {c : ℕ → ℝ}
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X}

local notation "Col" => D →L[ℝ] E
local notation "Hist" => Both (D →L[ℝ] E)
local notation "Info" => Table.Map (Line.Index P)

set_option maxHeartbeats 2600000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 8192

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {q : Family ℕ X H} {z₀ : H} {K : H → Table.Map (P × ℕ)}
    {A Z : Family ℕ X (Table.Map (Line.Index P))} {Y : Family ℕ X (Both (D →L[ℝ] E))}
    {U : Family ℕ X (Both (D →L[ℝ] E) →L[ℝ] Both (D →L[ℝ] E))}

theorem survey [CompleteSpace E] (hw : PositiveScale l w)
    (hq : BoundedCoeff l q) (ho : Tendsto (fun s => origin (q s)) l (𝓝 z₀))
    (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) (hη : η ∈ Set.Ioc (0:ℝ) 1)
    (hσ : σ ∈ Set.Ioo (0:ℝ) 1) (hγ : γ ∈ Set.Ioo (0:ℝ) (ρ*η))
    (hk : 1/2 < γ^k) (hs : 1/2 < σ*η^k)
    (out : Bool) (d : ℕ) (L : Table.Map P →L[ℝ] E →L[ℝ] E)
    (hc : ∀ j, |c j| ≤ (1/2:ℝ)^j)
    (hz : Evaluates l w q (fun z => Line.lift P hρ hσ (K z)) Z)
    (hu : Evaluates l w q (fun z => charged D γ out k d L c (K z)) U)
    (hm : Modulo l w v A Z) (hy : BoundedCoeff l Y) :
    Modulo l w v (Move.read (reduce γ (ρ*η)) (Series.product (live D η σ out k d L c) A Y))
      (Series.apply U (Move.read (reduce γ η) Y)) := by
  let R : (Hist) →L[ℝ] Hist := reduce γ (ρ*η)
  let R' : (Hist) →L[ℝ] Hist := reduce γ η
  let M := live D η σ out k d L c
  let Q := (ContinuousLinearMap.compL ℝ (Hist) (Hist) (Hist) R).comp M
  have he := (Resolve.image Q hz).close (hu.compose (Evaluates.constant R') hw.zero)
    hq ho hw (Eventually.of_forall fun z => ContinuousLinearMap.ext fun u =>
       frozen hρ hη hσ hγ hk hs out d L hc (K z) u)
  have h₁ : Close l w (Move.read R (Series.product M A Y)) (Series.product Q A Y) := by
    refine Close.of_diag fun s n x => ?_
    change R (Series.product M A Y s n (fun _ => x)) = _
    rw [Series.diag,map_sum,Series.diag]
    rfl
  have h₂ : Close l w (Series.product Q Z Y) (Series.apply (U ⋄ fixed X R') Y) := by
    have h₀ : Close l w (Series.product Q Z Y) (Series.apply (Move.read Q Z) Y) :=
      Close.of_diag fun s n x => by rw [Series.diag,Series.apply,Series.diag]; rfl
    exact h₀.trans (he.left (ContinuousLinearMap.id ℝ ((Hist) →L[ℝ] Hist)) hy)
  have h₃ := (fixed_action (a := w) R' Y).right (ContinuousLinearMap.id ℝ ((Hist) →L[ℝ] Hist)) hu.bounded
  exact (h₁.modulo v).trans ((hm.left Q hy).trans
    ((h₂.trans ((chain_apply U (fixed X R') Y).trans h₃)).modulo v))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end
