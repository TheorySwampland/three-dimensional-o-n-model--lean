module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Read

/-! A marked posterior evaluates by the active children alone, and a larger test support can be chosen before iterating. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap unitTest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet)
open Module MvPowerSeries Finset Filter
open LocalTest (regular blend)
open Selection.Return.Local
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous


open Letter.Period.Mark
open LocalTest (label)
open Meet.Reading (project)

variable {Θ : Type} [Fintype Θ] {c l : ℝ}
    {f : Report.Fourier m A Θ Δ c} {mark : Fin 2 → A → ℝ}

theorem active_pull (hf : f.Realizes v.K mark l) (t : Letter.Pattern A)
    {X : Finset Site} (h : Covers m l t.1 X) (x : Test) :
    observe a M t (Selection.Return.Local.posterior s x) =
      ∑ y, a.eval M (C (factors v.K t h y)) * observe a M ⟨X,y⟩ x := by
  have hj := congrArg (a.eval M) (joint (s := s) t x)
  have ht (p : R) : a.eval M (subst (Letter.step s.dynamics.F) p) = a.eval M p :=
    atRoot_step a.experiment.zero s.dynamics.graph.zero a.centered a.conjugacy M _
  rw [ht] at hj
  rw [← under,observe]
  let T := s.dynamics.T s.dynamics.potential
  change a.eval M (reading s.dynamics.Q
    (linear ((label (hk := v.fixed)).mark t.1 t.2) (backward s.dynamics.b T x))) = _
  have hp := active_map (v := v) (r := r) hf t h
  unfold marks at hp
  rw [← hj,hp,weightMap,LinearMap.sum_apply,map_sum,map_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [LinearMap.smul_apply,map_smul,smul_eq_mul,map_mul]
  rfl

theorem refine_observe (t : Letter.Pattern A) {X : Finset Site} (h : t.1 ⊆ X)
    (x : Test) : observe a M t x =
      ∑ y : ↥X → A, (if Meet.Reading.project h y = t.2 then 1 else 0) * observe a M ⟨X,y⟩ x := by
  simp only [ite_mul,one_mul,zero_mul,← Finset.sum_filter]
  change a.eval M (reading s.dynamics.Q ((marks v r).mark t.1 t.2 x)) = _
  rw [← (marks v r).marginal h t.2 x,map_sum,map_sum]
  rfl


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
