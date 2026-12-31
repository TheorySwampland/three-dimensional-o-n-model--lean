module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Magnetic.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Operator
import Mathlib.Tactic.Positivity

/-! Obtain the first magnetic replacement on the high-mark sheet.
The residual uses the chosen radius of the magnetic gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply

open Critical Network Network.Flow Network.Flow.Slot Filter
open Eliminate (low)
open Letter.Period.Magnetic.Report (Replacement)
open Network.Flow.Joint.Change (exterior exterior_analytic)
open scoped Ring Topology

variable {Q : FieldLaw 2} {Δ p d u σ : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {η : Wide} (X : Supply κ Q Δ p d u η) (h : Gap σ Q Δ d)

local notation "W" => Table.Map X.F.Tone

def loop (v : W) := High.kernel (X.magnetic h.room) X.c X.m.a
  (table X.m.a X.o η v) (exterior X.F X.h X.o v)

def remainder (n : ℕ) (v : W) := extract (X.m.a*X.discount σ) n (X.loop h v)

def first (k : ℕ) (v : W) : (Fin 2 → Mass X.F u) →L[ℝ] ℝ :=
  (factor X.o η v ^ (2*k) / 2) • ∑ c : Fin 2,
    (X.h.probe X.o k c v).comp ((1 - X.remainder h 0 v).comp (ContinuousLinearMap.proj c))

variable (s : Spectrum Q Δ)

include s in
theorem loop_analytic : AnalyticAt ℝ (X.loop h) X.base := by
  have hu : IsUnit (denominator X.F (X.discount σ) (table X.m.a X.o η X.base)) := by
    rw [base,← X.ladder]
    exact X.magnetic_unit s h
  obtain ⟨v,hv⟩ := hu
  have hi : AnalyticAt ℝ Ring.inverse
      (denominator X.F (X.discount σ) (table X.m.a X.o η X.base)) := hv ▸ analyticAt_inverse v
  have hd := (denominator X.F (X.discount σ)).analyticAt (table X.m.a X.o η X.base)
  have ht := (hi.comp hd).comp (table_analytic X.m.a X.o η)
  have hm := ((Line.move (E := Mass X.F u) (F := κ → ℝ) 0).analyticAt _).comp
    (exterior_analytic X.F X.h X.o X.base)
  exact analyticAt_const.add (analytic_comp analyticAt_const (analytic_comp analyticAt_const
    (analytic_comp ht (analytic_comp hm analyticAt_const))))

include s in
theorem remainder_analytic (n : ℕ) : AnalyticAt ℝ (X.remainder h n) X.base :=
  ((extract (E := Mass X.F u) (G := Mass X.F u) (X.m.a*X.discount σ) n).analyticAt _).comp
    (X.loop_analytic h s)

include s in
theorem first_analytic (k : ℕ) : AnalyticAt ℝ (X.first h k) X.base := by
  refine ((X.gauge.analytic.pow (2*k)).div_const (c := 2)).smul
    (Finset.analyticAt_fun_sum _ fun c _ => ?_)
  exact analytic_comp (X.h.probe_analytic X.o k c _)
    (analytic_comp (analyticAt_const.sub (X.remainder_analytic h s 0)) analyticAt_const)

def replacement (k : ℕ) : Replacement X.F u Δ σ where
  base := X.base
  factor := factor X.o η
  first := X.first h k
  leg := X.h.phi X.c X.o
  residual := X.remainder h
  initial := X.gauge.initial
  analytic_factor := X.gauge.analytic
  analytic_first := X.first_analytic h s k
  analytic_leg := X.h.phi_analytic X.c X.o X.gauge
  analytic_residual := X.remainder_analytic h s
  decay := by
    refine ⟨‖X.loop h X.base‖+1,by positivity,fun n => ?_⟩
    rw [← X.restore σ]
    exact (extract_le (mul_pos X.m.positive (X.discount_pos σ)) n (X.loop h X.base)).trans
      (mul_le_mul_of_nonneg_right (lt_add_one _).le
        (pow_nonneg (inv_pos.mpr (mul_pos X.m.positive (X.discount_pos σ))).le _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply
end
