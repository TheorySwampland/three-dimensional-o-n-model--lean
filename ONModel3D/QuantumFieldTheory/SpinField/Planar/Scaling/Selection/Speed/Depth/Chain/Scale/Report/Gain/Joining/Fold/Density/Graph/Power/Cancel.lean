module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Power.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Resolve.Solve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Evaluation
import Mathlib.Tactic.Ring

/-! Replace the final moving step in every prefix by the same stationary ratio before taking the operator inverse. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Power

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move
open Line (fee)
open scoped Topology Classical

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X}
    {r ρ σ : ℝ}
    {J : Steps X} {P : Family ℕ X ℝ} {U V A : Family ℕ X Grid}

theorem action_entry (P : Family ℕ X ℝ) (A : Family ℕ X Grid) (s n : ℕ) (x : X)
    (b : Axis) (r σ : ℝ) :
    Series.apply (Move.read (act r σ) P) A s n (fun _ => x) b =
      ∑ i ∈ range (n+1), P s i (fun _ => x) *
        delay r σ (A s (n-i) (fun _ => x)) b := by
  rw [Series.apply,Series.diag]
  exact map_sum (Table.eval b) _ _

theorem replacement (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) (hσ : σ ∈ Set.Ioo (0:ℝ) 1)
    (hs : ∀ᶠ s in l, Safe r J s)
    (hu : Scaled (Safe r J) (Real.sqrt ρ) (Real.sqrt σ) (fun _ _ => P) U)
    (hv : Scaled (Safe r J) (Real.sqrt ρ) (Real.sqrt σ) (run r J) V)
    (ha : Scaled (Safe r J) ρ σ (run r J) A) :
    Close l w (Move.read (delay r σ) (Series.product Flow.times U V))
      (Series.apply (Move.read (act r σ) P) A) := by
  refine Close.of_eventually ?_
  filter_upwards [hs] with s h n x
  refine Table.ext fun ⟨a,_,j⟩ => ?_
  change delay r σ (Series.product Flow.times U V s n (fun _ => x)) (a,(),j) =
    Series.apply (Move.read (act r σ) P) A s n (fun _ => x) (a,(),j)
  rw [action_entry]
  cases j with
  | zero => simp only [delay_zero,mul_zero,sum_const_zero]
  | succ j =>
    rw [delay_next,times_entry,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [hu s h,hv s h,delay_next,ha s h,
      mul_mul_mul_comm (fee (Real.sqrt ρ) (Real.sqrt σ) a j) _,Line.split hρ hσ]
    ring

def system (r σ : ℝ) (P : Family ℕ X ℝ) :=
  Series.identity ℕ X Grid - Move.read (act r σ) P

theorem equation {Z : Family ℕ X Grid}
    (hw : PositiveScale l w) (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) (hσ : σ ∈ Set.Ioo (0:ℝ) 1)
    (hs : ∀ᶠ s in l, Safe r J s)
    (hu : Scaled (Safe r J) (Real.sqrt ρ) (Real.sqrt σ) J U)
    (hz : Scaled (Safe r J) (Real.sqrt ρ) (Real.sqrt σ) (fun _ _ => P) Z)
    (hm : Modulo l w v U Z) (hV : BoundedCoeff l V)
    (hv : Scaled (Safe r J) (Real.sqrt ρ) (Real.sqrt σ) (run r J) V)
    (ha : Scaled (Safe r J) ρ σ (run r J) A) :
    Modulo l w v (Series.apply (system r σ P) A) (initial X hρ) := by
  have h₀ : IsIdentity l (Series.identity ℕ X Grid) := Eventually.of_forall fun _ _ _ => rfl
  have h₁ := (recurrence (w := w) hρ hσ hs hu hv ha).modulo v
  have h₂ := Move.read_modulo (delay r σ) hw (hm.left Flow.times hV)
  have h₃ := (replacement (w := w) hρ hσ hs hz hv ha).modulo v
  have hd := h₁.trans (h₂.trans h₃)
  refine ((apply_sub _ _ _).symm.modulo v).trans
    ((((h₀.action A).modulo v).sub hd.symm).trans ?_)
  rw [sub_sub_cancel]
  exact Modulo.refl _ _

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : E} {q : Family ℕ X E} {g : E → ℝ}
    {K : E → Table.Map (Unit × ℕ)} {Z : Family ℕ X Grid}

theorem seed_value (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) :
    Evaluates l w q (fun _ => seed hρ) (initial X hρ) := by
  refine ⟨bounded_constant _,fun y _ => Agree.eq fun m => .of_forall fun z => ?_⟩
  simp only [initial,values,jet_eq_sum,Finset.sum_range_succ',term,Function.comp_apply,
    constFormalMultilinearSeries_apply_succ,_root_.zero_apply,Finset.sum_const_zero,zero_add]
  rfl

theorem system_value (hP : Evaluates l w q g P) (r σ : ℝ) :
    Evaluates l w q (fun z => 1 - act r σ (g z)) (system r σ P) :=
  Resolve.difference (Evaluates.constant (ContinuousLinearMap.id ℝ Grid))
    (Line.linear (act r σ) hP)

theorem cancel (hw : PositiveScale l w) (hq : BoundedCoeff l q)
    (hc : Tendsto (fun s => origin (q s)) l (𝓝 c))
    (hr : 0 ≤ r) (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) (hσ : σ ∈ Set.Ioo (0:ℝ) 1)
    (hg : AnalyticAt ℝ g c) (hg₀ : r * ‖g c‖ < 1)
    (hK : ∀ᶠ z in 𝓝 c, ∀ j, K z ((),j) = (r * g z)^j)
    (hP : Evaluates l w q g P) (hA : BoundedCoeff l A)
    (hZ : Evaluates l w q (fun z => Line.lift Unit hρ hσ (K z)) Z)
    (hm : Modulo l w v (Series.apply (system r σ P) A) (initial X hρ)) :
    Modulo l w v A Z := by
  have hs : AnalyticAt ℝ (fun z => 1 - act r σ (g z)) c :=
    analyticAt_const.sub (((act r σ).analyticAt (𝕜 := ℝ) (g c)).comp hg)
  have hi : ∀ᶠ z in 𝓝 c, IsUnit (1 - act r σ (g z)) :=
    hs.continuousAt.tendsto.eventually (Units.isOpen.mem_nhds (unit hr hσ hg₀))
  have he := system_value hP r σ
  have ht : Close l w (Series.apply (system r σ P) Z) (initial X hρ) := by
    refine (Line.bilinear (ContinuousLinearMap.id ℝ (Grid →L[ℝ] Grid)) hw he hZ).close
      (seed_value hρ) hq hc hw ?_
    filter_upwards [hK] with z hz
    exact stationary hρ hσ hz
  exact cancel_evaluation hw hq hc hs hi he hA hZ.bounded (hm.trans (ht.symm.modulo v))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Power
end
