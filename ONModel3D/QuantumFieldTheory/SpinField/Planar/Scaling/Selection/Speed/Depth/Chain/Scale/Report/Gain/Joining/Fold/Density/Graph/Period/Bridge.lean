module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Change.Chain

/-! The one-step derivative is sampled at the earlier of the two actual visits. This order also applies to the edge adjacent to the central sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period

open Filter Asymptotics Finset Meet Selection.Path Selection.Path.Series Network
open Move Lag
open Lag.Ordinary (Light Encodes)
open Meet.Weight (actual)
open Meet.Resolvent (Sequence)
open Meet.Trajectory (layer)
open scoped Topology

variable {l : Filter ℕ} {w J : ℕ → ℝ}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} {Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {v : Family ℕ X X} {p q : Family ℕ X Y}
    {d : ℕ → X}

open Secant (derivative)
local notation "jac" => Series.identity ℕ X X + derivative v

variable (m : ∀ k, Clock.Motion l w J k R d v) (hf : Forward l w J R v)
include m hf
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

theorem adjacent (up : Bool) (n b : ℕ) :
    ∀ᶠ s in l, ∀ i ≤ depth w b s,
      Align.Through n ((Move.renewal v (move (time up (src up i)) s)).comp
        (Ordinary.argument R s (time up (src up i))))
        (Ordinary.argument R s (time up (dst up i))) := by
  let a := m 1
  filter_upwards [a.follows n,hf n,shared a.positive a.common a.next b 1]
    with s hb ha h i hi
  have he := (Nat.succ_le_succ hi).trans h.1
  cases up
  · have hv : move (-((i+1:ℕ):ℤ)) s = s-(i+1) := by unfold move; omega
    change Align.Through n ((Move.renewal v (move (-((i+1:ℕ):ℤ)) s)).comp _) _
    rw [hv]
    exact hb i he
  have hv : move (i:ℤ) s = s+i := by unfold move; omega
  change Align.Through n ((Move.renewal v (move (i:ℤ) s)).comp _) _
  rw [hv]
  exact ha i he

variable [CompleteSpace X]

theorem slope_values (up : Bool) (n b : ℕ) :
    ∀ᶠ s in l, ∀ i ≤ depth w b s, ∀ x,
      slope w J R up (dst up i) s n (fun _ => x) =
        (sample w J R jac up (src up i) ⋄ slope w J R up (src up i)) s n (fun _ => x) := by
  let a := m 1
  filter_upwards [adjacent m hf up (n+1) b,lag_window a.positive a.common a.next b 1]
    with s he hl i hi x
  have h₁ := (hl (src up i) (by cases up <;> simp [src] <;> omega)).1
  have h₂ := (hl (dst up i) (by cases up <;> simp [dst] <;> omega)).1
  have hd := (he i hi).derivative n le_rfl
  rw [Series.chain,Series.diag]
  simp only [slope,sample,lagCut,ite_eq_left h₁,ite_eq_left h₂,Clock.signed]
  rw [← hd,Series.derivative_chain _ (Ordinary.argument_zero a.zero _ _),Panel.renewal_derivative]
  rfl

theorem slope_shift (up : Bool) :
    Parallel l w v (fun i => slope w J R up (dst up i))
      (fun i => (jac) ⋄ slope w J R up (src up i)) := by
  let a := m 1
  obtain ⟨hl,hr⟩ := Stacked.index (slope_bound (w := w) (J := J) a.growth up) up
  have h := ((parallel_jacobian m hf up).index a.positive up).1
  exact (Parallel.local a.positive hr (h.left.chain hl) (slope_values m hf up)).trans
    (h.chain hl.refl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period
end
