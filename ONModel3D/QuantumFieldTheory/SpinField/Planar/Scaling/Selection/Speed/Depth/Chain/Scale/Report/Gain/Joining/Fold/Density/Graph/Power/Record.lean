module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Power.Pack
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Power.Cancel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Power.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Linear
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pass the simultaneous moving-step comparison and the true finite readings to a record of all normalized products. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Power

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move
open Network.Flow (Frame Wide)
open scoped Topology Classical

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X}
    {r ρ σ : ℝ}
    {κ : Type} {F : Frame κ} {β : ℝ}
    {c : Table.Map F.Tone} {q : Family ℕ X (Table.Map F.Tone)}
    {J : Steps X} {T : Samples X} {P : Family ℕ X ℝ}
    {g : Table.Map F.Tone → ℝ} {K : Table.Map F.Tone → Table.Map (Unit × ℕ)}

def Compared (l : Filter ℕ) (w : ℕ → ℝ) (v : Family ℕ X X) (J : Steps X)
    (P : Family ℕ X ℝ) : Prop :=
  ∀ {ρ σ : ℝ}, ρ ∈ Set.Ioo (0:ℝ) 1 → σ ∈ Set.Ioo (0:ℝ) 1 →
    ∃ U Z : Family ℕ X Grid, BoundedCoeff l U ∧ Scaled (fun _ => True) ρ σ J U ∧
      Scaled (fun _ => True) ρ σ (fun _ _ => P) Z ∧ Modulo l w v U Z

theorem Compared.prefix (h : Compared l w v J P) (hr : 0 ≤ r) :
    Available l (Safe r J) (run r J) := by
  have hJ : Available l (Safe r J) J := by
    intro ρ σ hρ hσ
    obtain ⟨U,_,hU,hu,_⟩ := h hρ hσ
    exact ⟨U,hU,fun s _ => hu s trivial⟩
  intro ρ σ hρ hσ
  exact hJ.run hr hρ hσ

theorem Compared.record (h : Compared l w v J P) (hw : PositiveScale l w)
    (hq : BoundedCoeff l q) (hc : Tendsto (fun s => origin (q s)) l (𝓝 c))
    (hb : 0 < β) (hs : ∀ᶠ s in l, Safe β⁻¹ J s)
    (hg : AnalyticAt ℝ g c) (hg₀ : β⁻¹ * ‖g c‖ < 1)
    (hK : AnalyticAt ℝ K c) (he : ∀ᶠ z in 𝓝 c, ∀ j, K z ((),j) = (β⁻¹ * g z)^j)
    (hP : Evaluates l w q g P) (ht : Follows l w J T) :
    Line.Record l w v q K (traceAt β T 0) := by
  intro ρ σ hρ hσ
  have hr := (inv_pos.mpr hb).le
  have hp : Available l (Safe β⁻¹ J) (run β⁻¹ J) := h.prefix hr
  obtain ⟨A,hA,ha⟩ := hp hρ hσ
  obtain ⟨V,hV,hv⟩ := hp (Line.root hρ) (Line.root hσ)
  obtain ⟨U,Z,_,hu,hz,hm⟩ := h (Line.root hρ) (Line.root hσ)
  obtain ⟨_,hk⟩ := hK
  have heval := Line.linear (Line.lift Unit hρ hσ) (Evaluates.field hk hq hc hw.zero)
  refine ⟨A,_,hA,heval,?_,reads hs ha ht⟩
  exact cancel hw hq hc hr hρ hσ hg hg₀ he hP hA heval
    (equation hw hρ hσ hs (fun s _ => hu s trivial) (fun s _ => hz s trivial) hm hV hv ha)

variable {D : ℤ → Family ℕ X ℝ}

open Line (fee)

def stamp (b : ℤ) (d : ℕ) (y : Axis) : ℤ := time b d y.1 y.2.2

theorem selection (hw : PositiveScale l w) (b : ℤ) (d : ℕ)
    (hf : Period.Parallel l w v (fun i => D (i:ℤ)) (fun _ => P))
    (hb : Period.Parallel l w v (fun i => D (-(i:ℤ))) (fun _ => P)) :
    Compared l w v (steps b d D) P := by
  intro ρ σ hρ hσ
  obtain ⟨ξ,hξ,c,hc,h⟩ := (time_paid b d).price hρ hσ
  let m (y : Axis) := fee ρ σ y.1 y.2.2 / ξ^(stamp b d y).natAbs
  have hm (y : Axis) : ‖m y‖ ≤ c := by
    have hp := pow_pos hξ.1 (stamp b d y).natAbs
    unfold m
    rw [Real.norm_of_nonneg (div_nonneg (fee_nonneg hρ hσ _ _) hp.le),div_le_iff₀ hp]
    exact h y.1 () y.2.2
  let Z : Grid := Table.ofBound m .of_discrete c hm
  let L : ℝ →L[ℝ] Grid := (ContinuousLinearMap.id ℝ ℝ).smulRight Z
  have he (x : ℝ) (a : ℤ) (j : ℕ) :
      ξ^(stamp b d (a,(),j)).natAbs * L x (a,(),j) = fee ρ σ a j * x := by
    let k := (stamp b d (a,(),j)).natAbs
    change ξ^k * (x * (fee ρ σ a j / ξ^k)) = _
    rw [mul_left_comm,mul_div_cancel₀ _ (pow_pos hξ.1 k).ne',mul_comm]
  have hs : Measurable (stamp b d) := .of_discrete
  obtain ⟨U,hU,hM,hu⟩ := Shift.linear (D := D) hw hξ hs L hf hb
  refine ⟨U,_,hU,?_,?_,hM⟩
  · intro s _ n x a j
    exact (hu s n x (a,(),j)).trans (he _ _ _)
  · intro s _ n x a j
    exact he (P s n x) a j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Power
end
