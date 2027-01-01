module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Tiny

/-! Each separated word has an analytic extension on the common domain, obtained from one fine period and the actual analytic dimension. -/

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

open Joint.Detect (tiny tiny_legal lattice)

def fine (w : Family) (h : Function.Injective (locations w)) : Spacing :=
  F.finer (tiny_legal F h).exists.choose

omit [Fintype κ] in
theorem fine_ok (w : Family) (h : Function.Injective (locations w)) :
    Legal F.protect F.ratio.val (tiny w (fine (F := F) w h)).2 ∧
    F.Tuned (tiny w (fine (F := F) w h)) :=
  ⟨(tiny_legal F h).exists.choose_spec,fun _ => Slot.tuned_of_power F (Joint.Detect.lattice F _)⟩

def pull (w : Family) (z : X) : ℝ :=
  if h : Function.Injective (locations w) then
    let d := fine (F := F) w h
    y.adjust w d z * Mark.datum o η y.x (tiny w d) z
  else 0

theorem datum (w : Family) {z : X} (hx : AnalyticAt ℝ y.x z) :
    AnalyticAt ℝ (Mark.datum o η y.x w) z := by
  let g := fun u => y.x (u+z)
  have hg : AnalyticAt ℝ g 0 := hx.comp_of_eq (analyticAt_id.add analyticAt_const) (zero_add z)
  have he : Mark.datum o η y.x w = (Mark.datum o η g w) ∘ fun u => u-z := by
    funext u
    simp only [Function.comp_apply,Mark.datum,g,sub_add_cancel]
  rw [he]
  exact (Mark.datum_analytic o η hg w).comp_of_eq
    (analyticAt_id.sub analyticAt_const) (sub_self z)

theorem pull_analytic (w : Family) {z : X}
    (hx : AnalyticAt ℝ y.x z) (he : AnalyticAt ℝ y.exponent z) :
    AnalyticAt ℝ (y.pull w) z := by
  unfold pull
  by_cases h : Function.Injective (locations w)
  · simp only [dite_eq_left h]
    exact (y.adjust_analytic _ _ he).mul (y.datum _ hx)
  simp only [dite_eq_right h]
  exact analyticAt_const

theorem pull_sample (w : Family) :
    Germ.sample a.drift M (y.pull w) = Mark.moment (u.jet M) w := by
  unfold pull
  by_cases h : Function.Injective (locations w)
  · let d := fine (F := F) w h
    have hh := fine_ok (F := F) w h
    simp only [dite_eq_left h]
    rw [Germ.sample_mul _ _ (f := y.adjust w d) (g := Mark.datum o η y.x (tiny w d))
      (y.adjust_analytic _ _ y.analytic_height) (y.datum _ y.analytic),
      y.plain M _ hh.1 hh.2 (fun _ => rfl)]
    exact (y.transfer M w d h).symm
  simp only [dite_eq_right h,Germ.sample_const,zero_smul]
  rw [Short.Free.Fields.jet,Short.Free.Fields.read,Short.Free.functional_word,
    Short.Free.value,ite_eq_right h]

end Survey

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
