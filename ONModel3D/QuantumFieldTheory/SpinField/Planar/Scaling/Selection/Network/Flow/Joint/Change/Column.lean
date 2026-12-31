module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.PeriodData
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Conjugate

/-! The local energy-three column from the solution of the period
equation, with its full inverse pairing and its original coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change

open Slot (Room Placement Mass put_analytic)
open Speed.Depth.Radial.Magnetic.Word (period_power period_power_analytic)
open Chart (analytic_comp)

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Frame κ} {N : Tuning κ} {r : ℕ} {o : F.Tables} {V : Family → ℝ}
    (s : F.Solvable ι N r o V) (u : Wide) {q : ℝ}
local notation "X" => Table.Map F.Tone
local notation "W" => (Fin r → ℝ)

def dual (x : X) : (κ → ℝ) →L[ℝ] κ → ℝ :=
  matrix (s.twin.sampled u (F.put o u.width x))

theorem dual_analytic : AnalyticAt ℝ (dual s u) (F.slice o u.width) :=
  (ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := Table.Map (κ × κ))
    (F := (κ → ℝ) →L[ℝ] κ → ℝ) matrix _).comp ((s.twin.analytic_sampled u).comp_of_eq
    (put_analytic o u _) (F.put_slice o u.width))

def lift (L : (ι → ℝ) →L[ℝ] κ → ℝ) (x : X) : W →L[ℝ] κ → ℝ :=
  (dual s u x).comp (L.comp ((s.equationAt u).solution x).2.1)

theorem lift_analytic (L : (ι → ℝ) →L[ℝ] κ → ℝ) :
    AnalyticAt ℝ (lift s u L) (F.slice o u.width) :=
  analytic_comp (dual_analytic s u)
    (analytic_comp analyticAt_const (analyticAt_fst.comp (analyticAt_snd.comp (s.equationAt u).analytic)))

variable {u} (h : Room F q u (F.ratio.val^3)) (p : Placement F q)
    (L : (ι → ℝ) →L[ℝ] κ → ℝ)

def localColumn (x : X) : W →L[ℝ] Mass F q :=
  h.armSum (Flow.spread ((p.column u).comp (lift s u L x))
    (period_power F.long ((s.equationAt u).period x)))

variable {s}

set_option maxHeartbeats 1200000 in
theorem localColumn_analytic (a : s.PeriodData) :
    AnalyticAt ℝ (localColumn s h p L) (F.slice o u.width) := by
  have h₁ := analytic_comp (analyticAt_const (v := p.column u)) (lift_analytic s u L)
  have h₂ := (period_power_analytic F.long).comp_of_eq
    (s.equationAt u).period_analytic (a.period_zero u)
  have h₃ := (ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := W →L[ℝ] Mass F q)
    (F := Seq (W →L[ℝ] W) →L[ℝ] Seq (W →L[ℝ] Mass F q)) Flow.spread _).comp h₁
  exact (ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := Seq (W →L[ℝ] Mass F q))
    (F := W →L[ℝ] Mass F q) h.armSum _).comp (Flow.analytic_apply h₃ h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change
end
