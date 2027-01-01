module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Untuned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Dual

/-! The common analytic reading has exactly the original real pairing at zero. -/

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
local notation "β" => (width m:ℝ)

namespace Survey

variable (y : Survey u o η) (M : ℕ)

local notation "π₀" => Letter.Period.Separated.project a.drift M
local notation "τ" => Mark.Trace.jet a.drift M
local notation "J" => Letter.Period.Separated.Quotient a.drift M

open Equator.Rigid (normalizedKernel)
open Mark (Agrees gram)
open Critical.Interaction (Kernel)
open Short.Free (list_pins)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue_read)

theorem base_word (w : Family) :
    Mark.moment (y.lifted 0) w = constantCoeff (Mark.moment u.form w) := by
  have he := congrArg (residue (M := 0) a.experiment.zero)
    ((u.reduced 0).moment w)
  have hl := congrArg (fun f : (Fin r → ℝ) → ℝ => f 0) (y.lifted_word w)
  refine hl.trans ?_
  have ht := y.pull_sample 0 (Mark.Source.list id (Short.Free.pins w))
  rw [Mark.moment,list_pins] at ht
  rw [← Germ.sample_zero _ 0 a.experiment.zero (y.pull _),ht]
  change residue a.experiment.zero (reduce a.drift 0 _) =
      residue a.experiment.zero (Mark.moment (u.jet 0) w) at he
  rw [reduce,AlgHom.comp_apply,residue_project,residue_read] at he
  exact he.symm

theorem base : Agrees (y.lifted 0) (normalizedKernel Q) Δ := by
  intro z hz
  refine Eq.trans ?_ (u.physical 0 _ hz)
  refine Submodule.span_induction (p := fun t _ => y.lifted 0 t =
    u.read 0 (UniqueCFT.Rigidity.Arc.QuotientRing.residue a.drift 0 a.experiment.zero) t)
    ?_ (by rw [map_zero,map_zero]) (fun _ _ _ _ ha hb => by rw [map_add,map_add,ha,hb])
    (fun _ _ _ ha => by rw [map_smul,map_smul,ha]) hz
  rintro _ ⟨w,_,rfl⟩
  exact (y.base_word w).trans ((u.base 0).moment w)

variable {T : Type} [Fintype T] {H : Frame T} {N : Tuning T}
    {k : Mobius.Table.Kit T}
    {f : (T → ℝ) →L[ℝ] Uniqueness.Rank.Radial.Wall.Read.space Q Δ}
    {g : Uniqueness.Rank.Radial.Wall.Read.space Q Δ →L[ℝ] T → ℝ}
    {D : (T → ℝ) →L[ℝ] T → ℝ}

theorem unit (hr : Realization H N (normalizedKernel Q) Δ k f g D)
    (hu : IsUnit (g.comp f)) : IsUnit (matrixAt H y.lifted 0) := by
  have he : matrixAt H y.lifted 0 = g.comp f :=
    ContinuousLinearMap.ext fun t => DFunLike.congr_fun (y.base.real_gram hr) t
  rwa [he]

variable {y} {z : (Fin r → ℝ)} {K : Kernel 2} {δ : ℝ}

theorem Reads.empty (h : y.Reads z K δ) (w : Family) (hw : w.1 = 0) :
    Mark.moment (law K δ) w = 1 := by
  have he (i : Fin w.1) : False := Nat.not_lt_zero _ (i.isLt.trans_eq hw)
  rw [← h.2 w (fun {i} => (he i).elim) (fun i => (he i).elim) (fun i => (he i).elim),
    Mark.datum,value,ite_eq_left hw]

end Survey

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
