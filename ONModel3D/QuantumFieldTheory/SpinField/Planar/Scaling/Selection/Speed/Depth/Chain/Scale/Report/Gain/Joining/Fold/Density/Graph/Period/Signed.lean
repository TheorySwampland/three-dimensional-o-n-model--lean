module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Backward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Half
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Parallel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Tangent

/-! Use a common trajectory and the same base displacement in both directions. The derivative of the local update is recentered as an ordinary operator table. -/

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


def time (up : Bool) (i : ℕ) : ℤ := if up then (i:ℤ) else -(i:ℤ)

def sample (w J : ℕ → ℝ) (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (p : Family ℕ X Y) (up : Bool) :=
  lagCut w J (fun i => Clock.signed R p (time up i))

theorem time_abs (up : Bool) (i : ℕ) : (time up i).natAbs = i := by
  cases up <;> simp [time]

theorem time_zero (up : Bool) : time up 0 = 0 := by cases up <;> simp [time]

theorem Forward.narrowed {g : Filter ℕ} {J₀ : ℕ → ℝ}
    (hf : Forward g w J₀ R v) (hl : l ≤ g)
    (hN : ∀ᶠ s in l, actual w J s ≤ actual w J₀ s) : Forward l w J R v := by
  intro n
  filter_upwards [(hf n).filter_mono hl,hN] with s hs h i hi
  exact hs i (hi.trans h)

variable (m : ∀ k, Clock.Motion l w J k R d v) (hf : Forward l w J R v)
include m hf

theorem parallel_sample [CompleteSpace Y] (hp : BoundedCoeff l p)
    (htp : Translates l w d p (fun t => p (t+1))) (up : Bool) :
    Parallel l w v (sample w J R p up) (fun _ => p) := by
  intro k hk
  let a := m k
  have h : ∃ P, Encodes k (sample w J R p up) P ∧ BoundedCoeff l P ∧
      Modulo l w v P (Move.read (Ordinary.repeated k) p) := by
    cases up
    · exact negative_half a hp htp hk
    exact positive_half a.positive a.common a.uniform a.nonneg a.next a.growth a.zero hf
      a.speed a.bounded a.base a.flat a.translates hp htp hk
  obtain ⟨P,he,hb,hm⟩ := h
  exact ⟨P,_,he,Ordinary.repeated_encoded k p,hb,bounded_linear _ hp,hm⟩

open Secant (derivative)

theorem parallel_jacobian [CompleteSpace X] (up : Bool) :
    Parallel l w v (sample w J R (Series.identity ℕ X X + derivative v) up)
      (fun _ => Series.identity ℕ X X + derivative v) := by
  let a := m 1
  have hv' : BoundedCoeff l (fun s => v (s+1)) :=
    bounded_reindex a.bounded (Contact.shifted a.positive a.common le_rfl)
  have ht := tangent_translation a.positive a.speed a.bounded hv' a.translates
  exact parallel_sample m hf (bounded_add bounded_identity (bounded_deriv a.bounded))
    (augmented_translation a.positive a.speed (bounded_deriv a.bounded) (bounded_deriv hv') ht) up

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period
end
