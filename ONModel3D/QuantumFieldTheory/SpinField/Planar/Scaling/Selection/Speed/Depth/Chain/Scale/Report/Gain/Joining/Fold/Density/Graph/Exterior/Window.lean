module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Survey
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Accurate
import Mathlib.Tactic.Positivity

/-! Convert the measured table into one bounded column which satisfies both the analytic congruence and the actual finite shell formula at every requested precision. -/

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
set_option synthInstance.maxSize 1536

variable {κ : Type} {F : Flow.Frame κ} {q : Family ℕ X (Table.Map F.Tone)}
    {z₀ : Table.Map F.Tone} {K : Table.Map F.Tone → Table.Map (P × ℕ)}
    {T : Line.Trace X P} {Y : Family ℕ X (Both (D →L[ℝ] E))}
    {U : Family ℕ X (Both (D →L[ℝ] E) →L[ℝ] Both (D →L[ℝ] E))}

theorem discounts (hγ : 0 < γ) (hk : 1/2 < γ^k) (hη : γ < η) :
    (∃ ρ ∈ Set.Ioo (0:ℝ) 1, γ < ρ*η) ∧ (∃ σ ∈ Set.Ioo (0:ℝ) 1, 1/2 < σ*η^k) := by
  have h := hγ.trans hη
  obtain ⟨ρ,h₁,h₂⟩ := exists_between ((div_lt_one h).mpr hη)
  have hp := pow_pos h k
  obtain ⟨σ,h₃,h₄⟩ := exists_between
    ((div_lt_one hp).mpr (hk.trans_le (pow_le_pow_left₀ hγ.le hη.le k)))
  exact ⟨⟨ρ,⟨(div_pos hγ h).trans h₁,h₂⟩,(div_lt_iff₀ h).mp h₁⟩,
    ⟨σ,⟨(div_pos (by norm_num) hp).trans h₃,h₄⟩,(div_lt_iff₀ hp).mp h₃⟩⟩

set_option maxHeartbeats 5000000 in
theorem windowed [Fintype P] [DiscreteMeasurableSpace P] [CompleteSpace E]
    (hw : PositiveScale l w) (hq : BoundedCoeff l q)
    (ho : Tendsto (fun s => origin (q s)) l (𝓝 z₀))
    (hR : Line.Record l w v q K T)
    (hγ : γ ∈ Set.Ioo (0:ℝ) 1) (hk : 1/2 < γ^k) (hη : η ∈ Set.Ioo γ 1)
    (out : Bool) (d : ℕ) (L : Table.Map P →L[ℝ] E →L[ℝ] E)
    (hc : ∀ j, |c j| ≤ (1/2:ℝ)^j)
    (hu : Evaluates l w q (fun z => charged D γ out k d L c (K z)) U)
    (hy : BoundedCoeff l Y) :
    ∃ S : Family ℕ X (Both (D →L[ℝ] E)), BoundedCoeff l S ∧
      Modulo l w v S (Series.apply U (Move.read (reduce γ η) Y)) ∧
      (∀ s n x, matched (S s n x)) ∧
      (∀ n M : ℕ, ∀ᶠ B : ℝ in atTop, ∀ᶠ s in l, ∀ x : X, ∀ t : ℤ,
        B * window w s < |(t:ℝ)| → ‖branch t (S s n (fun _ => x))‖ ≤ w s ^ M * ‖x‖^n) ∧
      ∀ n M : ℕ, ∀ᶠ B : ℝ in atTop, ∀ᶠ s in l, ∀ m ≥ n, ∀ x : X, ∀ t : ℤ,
        |(t:ℝ)| ≤ B * window w s →
        ‖branch t (S s n (fun _ => x)) -
          weight γ t • finiteRow η out k d L c T Y s m n x t ⌈B * window w s⌉₊‖ ≤
          w s ^ M * ‖x‖^n := by
  obtain ⟨⟨ρ,hρ,hr⟩,⟨σ,hσ,hs⟩⟩ := discounts hγ.1 hk hη.1
  obtain ⟨A,Z,ha,hz,hm,he⟩ := hR hρ hσ
  let H := Series.product (live D η σ out k d L c) A Y
  let S := Move.read (reduce γ (ρ*η)) H
  have hb : BoundedCoeff l H := Series.bounded (live D η σ out k d L c) ha hy
  have hi : η ∈ Set.Ioc (0:ℝ) 1 := ⟨hγ.1.trans hη.1,hη.2.le⟩
  have hp : γ ∈ Set.Ioo (0:ℝ) (ρ*η) := ⟨hγ.1,hr⟩
  refine ⟨S,bounded_linear (F := Hist) (G := Hist) (reduce (E := Col) γ (ρ*η)) hb,?_,?_,outside hw hp hb,?_⟩
  · exact survey hw hq ho hρ hi hσ hp hk hs out d L hc hz hu hm hy
  · exact fun s n x => reduce_matched hp (H s n x)
  exact accurate hw hρ.1 hi hσ.1 hp hs out d L hc ha he hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end
