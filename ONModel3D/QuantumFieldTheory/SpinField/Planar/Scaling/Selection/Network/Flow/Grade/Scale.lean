module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey

/-! Positive leg lengths need no rational relation to the period. Evaluate their powers by scalar analytic substitution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Short (units locations)
open Letter.Period.Separated (residue residue_project)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)
open MvPowerSeries Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Letter.Packet.Field.Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} {u : Short.Free.Fields a α}
    {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables} {η : Wide}

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "X" => (Fin r → ℝ)
local notation "β" => (width m:ℝ)

namespace Survey

variable (y : Survey u o η) (M : ℕ)

local notation "π₀" => Letter.Period.Separated.project a.drift M
local notation "τ" => Mark.Trace.jet a.drift M
local notation "J" => Letter.Period.Separated.Quotient a.drift M

theorem analytic_power {t : ℝ} (ht : 0 < t) {z : X}
    (h : AnalyticAt ℝ y.exponent z) : AnalyticAt ℝ (fun w => t^y.exponent w) z := by
  simp only [Real.rpow_def_of_pos ht]
  exact (analyticAt_const.mul h).rexp'

theorem power (t : ℝ) (ht : 0 < t) :
    Germ.sample a.drift M (fun z => t ^ y.exponent z) = π₀ (u.charge M t) := by
  have hb := Selection.Return.Local.Smooth.base_one v
  have hs := one_pos.trans hb
  let f : X → ℝ := fun z => β⁻¹ ^ y.exponent z
  have hf := y.analytic_power (inv_pos.mpr hs) y.analytic_height
  have h₀ : f 0 = constantCoeff u.ratio := by
    rw [u.prepared.base]
    simp only [f,y.at_zero,Real.inv_rpow hs.le,Real.rpow_neg hs.le]
  have h₁ : 0 < constantCoeff u.ratio := by
    rw [u.prepared.base]
    exact Real.rpow_pos_of_pos hs _
  have hh := sample_unary (t := u.ratio) a.experiment.zero ((π₀).comp (a.eval M))
    (f := f) hf h₀ (y.ratio M).symm (Short.Power.power_analytic β h₁ ht)
  have he : (fun z => t ^ Short.Power.degree β z) ∘ f = fun z => t ^ y.exponent z := by
    funext z
    rw [Function.comp_apply,show f z = β ^ (-y.exponent z) by
      rw [Real.rpow_neg hs.le]; exact Real.inv_rpow hs.le _,Short.Power.degree_at β hb]
  rw [he] at hh
  exact hh.symm

def adjust (w : Family) (d : Spacing) (z : X) :=
  ∏ i, ((w.2 i).first / d.val) ^ y.exponent z

theorem adjust_analytic (w : Family) (d : Spacing) {z : X} (h : AnalyticAt ℝ y.exponent z) :
    AnalyticAt ℝ (y.adjust w d) z :=
  Finset.analyticAt_fun_prod _ fun i _ =>
    y.analytic_power (div_pos (w.2 i).first_pos d.property) h

theorem adjust_sample (w : Family) (d : Spacing) :
    Germ.sample a.drift M (y.adjust w d) =
      ∏ i, π₀ (u.charge M ((w.2 i).first / d.val)) := by
  let C (i : Fin w.1) := (w.2 i).first / d.val
  have hp (i) : 0 < C i := div_pos (w.2 i).first_pos d.property
  let W (i : Fin w.1) (z : X) := C i ^ y.exponent z
  have hh (s : Finset (Fin w.1)) :
      Germ.sample a.drift M (fun z => ∏ i ∈ s, W i z) =
        ∏ i ∈ s, π₀ (u.charge M (C i)) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty,Germ.sample_const,one_smul]
    | @insert i s h ih =>
      simp only [Finset.prod_insert h]
      rw [Germ.sample_mul _ _ (f := W i) (g := fun z => ∏ j ∈ s, W j z)
        (y.analytic_power (hp i) y.analytic_height)
        (Finset.analyticAt_fun_prod _ fun j _ => y.analytic_power (hp j) y.analytic_height),ih]
      exact congrArg (· * _) (y.power M (C i) (hp i))
  exact hh Finset.univ

end Survey

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
