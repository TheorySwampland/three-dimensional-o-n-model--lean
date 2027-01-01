module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Nil
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Stationary

/-! The low table determines the same scalar exponent at the original magnetic radix in every stationary jet. -/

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

structure Survey (u : Short.Free.Fields a α) (o : F.Tables) (η : Wide) where
  x : X → Table.Map F.Tone
  analytic : AnalyticAt ℝ x 0
  anchored : x 0 = F.slice o η.width
  gauge : Slot.Gauge o η Δ
  fit : Fit F
  tuning : Tuning κ
  paid : F.Paid tuning F.bound
  lattice : ∃ l : ℤ, F.ends.unit.val = F.period^l
  common : ∃ l n : ℕ, 0 < l ∧ F.ratio.val^l = β^n
  book : Mark.Book κ
  dual : Module.End R (κ → R)
  trace : ∀ M, book.Printed (u.jet M) (Short.Free.Fields.dual a M dual)
    F ((Mark.Trace.jet a.drift M).diagram o η x)

namespace Survey

variable (y : Survey u o η) (M : ℕ)

def exponent := Slot.dimension o η ∘ y.x

theorem analytic_height : AnalyticAt ℝ y.exponent 0 :=
  y.gauge.dimension_analytic.comp_of_eq y.analytic y.anchored

theorem at_zero : y.exponent 0 = Δ := by
  rw [exponent,Function.comp_apply,y.anchored,y.gauge.height]

local notation "π₀" => Letter.Period.Separated.project a.drift M
local notation "τ" => Mark.Trace.jet a.drift M

theorem ratio : Germ.sample a.drift M (fun z => β⁻¹ ^ y.exponent z) =
    π₀ (a.eval M u.ratio) := by
  obtain ⟨l,n,hl,hd⟩ := y.common
  have hn : n ≠ 0 := by
    intro he
    rw [he,pow_zero] at hd
    exact (one_lt_pow₀ (Gain.large F) hl.ne').ne hd.symm
  have hh := u.jet_factor M y.fit y.paid y.lattice y.gauge y.analytic y.anchored (y.trace M)
  have h₁ := Print.scale_character τ y.analytic_height
  have h₂ := u.character (J := Letter.Period.Separated.Quotient a.drift M) M π₀
  have hr : Print.scale τ y.exponent F.ratio.val = (π₀ ∘ u.charge M) F.ratio.val :=
    (Print.scale_ratio τ y.gauge y.analytic y.anchored).trans hh
  have he : Print.scale τ y.exponent (β^n) = (π₀ ∘ u.charge M) (β^n) := by
    rw [← hd,h₁.pow F.ratio.property,h₂.pow F.ratio.property,hr]
  have hb := Selection.Return.Local.Smooth.base_one v
  have hc : residue a.experiment.zero (Print.scale τ y.exponent β) =
      residue a.experiment.zero ((π₀ ∘ u.charge M) β) := by
    change residue a.experiment.zero (Germ.sample a.drift M _) =
      residue a.experiment.zero (π₀ (u.charge M β))
    rw [Germ.sample_zero _ _ a.experiment.zero,y.at_zero,residue_project,Short.Free.Fields.charge,
      Selection.Return.Local.Pair.residue_eval,Short.Power.character_at _ _ hb u.prepared.base]
  have hv := Print.character_lattice a.experiment.zero h₁ h₂ (one_pos.trans hb) hc hn he (-1)
  rw [zpow_neg,zpow_one,Function.comp_apply,u.charge_radix] at hv
  exact hv

end Survey

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
