module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Frequency
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Exterior
public import NonzeroQFT.HankelBump
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single analytic sine reader in a placement box, including
the zero-frequency endpoint seen by bounded graph coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Network Network.Flow Letter.Period.Magnetic Letter.Period.Magnetic.Initial
open Slot (Local Mass point)
open Critical (componentTest)
open QFTInfra.Foundation (Point)
open Packing (Points cube)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (unitBumpTest isUnitBumpAt_unitBumpTest IsUnitBumpAt)
open MeasureTheory Filter
open scoped Topology Classical

namespace Column
variable {κ : Type} {F : Frame κ} {u Δ : ℝ} {η : Wide}


structure Kit (F : Frame κ) (u Δ : ℝ) (η : Wide) where
  q : ℝ
  σ : ℝ
  layout : Initial.Layout F u q
  pos : 0 < σ
  dimension : 0 < Δ
  room : 2 * (Δ + 2*σ) < 3
  loss : Placement.loss F η.val ≤ σ

abbrev Freq := Set.Icc (0:ℝ) 1

namespace Kit

variable (t : Kit F u Δ η)

def bump := unitBumpTest 0 t.q t.layout.inner

def leg (i : Fin 2) := componentTest (N := 2) i t.bump

theorem unit_bump : IsUnitBumpAt t.bump 0 t.q := isUnitBumpAt_unitBumpTest ..

theorem support (i : Fin 2) : Supported t.q (t.leg i) := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro x hx
  exact t.unit_bump.support (show t.bump x ≠ 0 from fun h => hx (by
    change t.bump x • EuclideanSpace.single i (1:ℝ) = 0
    rw [h,zero_smul]))

def channel (i : Fin 2) (j : Fin 2) := ⇑(channels (t.leg i) j)

theorem channel_eq (i j : Fin 2) (x : Point 2) :
    t.channel i j x = if j = i then t.bump x else 0 := by
  change t.bump x * (EuclideanSpace.single i (1:ℝ)) j = _
  by_cases h : j = i <;> simp [EuclideanSpace.single,PiLp.single_apply,h]

def momentAt (i : Fin 2) (d : ℝ) (L : Table.Map (Local F u)) (k : ℕ) :=
  ∑ c : Fin k → Fin 2, ∫ x, t.layout.reading η (t.channel i) d L c x
    ∂Measure.pi (fun _ => cube)

theorem exists_mode (i : Fin 2) (e : Freq) :
    ∃ Y : ℝ → Mass F u, AnalyticAt ℝ Y Δ ∧ ∀ d, |d-Δ| ≤ t.σ →
      ∀ L : Table.Map (Local F u),
      HasSum (fun k => multiplier e.val k / k.factorial * t.momentAt i d L k) (N.eval _ (Y d) L) :=
  t.layout.initial η t.pos t.dimension t.room t.loss (t.channel i)
    (fun j => (channels (t.leg i) j).continuous) _ (multiplier_bound e.property)

def mode (i : Fin 2) (e : Freq) := (t.exists_mode i e).choose

theorem analytic (i : Fin 2) (e : Freq) : AnalyticAt ℝ (t.mode i e) Δ :=
  (t.exists_mode i e).choose_spec.1

theorem represents (i : Fin 2) {e : Freq} (he : 0 < e.val) {d : ℝ} (hd : |d-Δ| ≤ t.σ)
    {μ : FieldLaw 2} {L : Table.Map (Local F u)} {Z : Field 2 → ℝ}
    (h : Exterior t.layout η d μ L Z) :
    N.eval _ (t.mode i e d) L =
      ∫ ω, Reference.Observation.sine e.val (ω (t.leg i)) * Z ω ∂μ.toMeasure := by
  have hf := t.support i
  refine ((t.exists_mode i e).choose_spec.2 d hd L).unique ?_
  refine (sine_moment h.regular h.moment hf.compact he).congr_fun fun k => ?_
  exact congrArg (fun y => multiplier e.val k / k.factorial * y) (h.power hf k)

def first (i : Fin 2) := t.mode i ⟨0,le_rfl,zero_le_one⟩ Δ

theorem first_eval (i : Fin 2) (L : Table.Map (Local F u)) :
    N.eval _ (t.first i) L = t.momentAt i Δ L 1 := by
  have hs := (t.exists_mode i ⟨0,le_rfl,zero_le_one⟩).choose_spec.2 Δ
    (by rw [sub_self,abs_zero]; exact t.pos.le) L
  refine hs.unique ?_
  refine (hasSum_ite_eq (1:ℕ) (t.momentAt i Δ L 1)).congr_fun fun k => ?_
  by_cases hk : k = 1 <;> simp [multiplier_first,hk]

end Kit
end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
