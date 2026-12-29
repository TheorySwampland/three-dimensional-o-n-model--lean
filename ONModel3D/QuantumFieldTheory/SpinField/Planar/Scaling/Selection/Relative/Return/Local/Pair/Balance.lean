module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Report

/-! The two possible infinitesimal insertions on the lattice control
the transfer of the neutral pair form. Every order uses a common Gram
matrix before evaluation on an arc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair

open Critical Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup Outer)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap average)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue residue_read)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet realForm inducedGroup inducedSpace)
open Terminal (Column Operator Infinitesimal)
open Letter.Period.Separated (along)
open Module MvPowerSeries Finset Filter
open scoped Classical Matrix Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r} {he : Outer v}
    {z : Level s he 3} (p : Projection z)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ) (w : Letter.Period.Neutral s)

local notation "B" => QuotientRing (Fin r) a.drift M
local notation "Table" => Matrix (EnergyIndex v 3) (EnergyIndex v 3) B

local notation "τ" => residue a.drift M a.experiment.zero

variable {n : ℕ} (hn : n ≤ M) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n)

local notation "J" => Jet ℂ n


open Letter.Axis (Along pair unit)

theorem balance {t : ℝ} (ht : t ≠ 0)
    (h : Along t (arcStep a M w ψ) (report p a M w ψ axisSite))
    (x y : Column (Fin r) n) :
    pair (arcTable p a M w ψ axisSite) (arcStep a M w ψ x) y =
      pair (arcTable p a M w ψ axisSite) x (arcStep a M w ψ y) := by
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro L
  rw [map_sub]
  apply tendsto_nhds_unique ((report_limit p a M w ψ axis_ne (arcStep a M w ψ x) y L).sub
    (report_limit p a M w ψ axis_ne x (arcStep a M w ψ y) L))
  simpa only [map_sub] using h.transfer ht (arc_nilpotent a M w ψ) x y L

theorem arc_reciprocity {t : ℝ} (ht : t ≠ 0)
    (h : Along t (arcStep a M w ψ) (report p a M w ψ axisSite)) :
    arcTable p a M w ψ axisSite * arcIncrement a M w ψ =
      (arcIncrement a M w ψ)ᵀ * arcTable p a M w ψ axisSite := by
  ext i j
  have h₀ := balance p a M w ψ ht h (unit i) (unit j)
  rw [arc_step_unit,arc_step_unit,map_add,LinearMap.add_apply,map_add,
    add_right_inj] at h₀
  let G (i j : Fin r) := arcTable p a M w ψ axisSite i j
  let D := arcIncrement a M w ψ
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine (Letter.Axis.pair_left G i (D.col j)).symm.trans (h₀.symm.trans
    ((Letter.Axis.pair_right G j (D.col i)).trans ?_))
  exact sum_congr rfl fun k _ => mul_comm (G k j) (D k i)

theorem reciprocity
    (h : ∀ n ≤ M, ∀ ψ : B →ₐ[ℝ] RealJet n, ∃ t : ℝ, t ≠ 0 ∧
      Along t (arcStep a M w ψ) (report p a M w ψ axisSite)) :
    form p a M w * a.measured M w.increment =
      (a.measured M w.increment)ᵀ * form p a M w := by
  apply form_transport
  ext i j
  apply Letter.Period.Separated.ext
  intro n hn ψ
  obtain ⟨t,ht,hψ⟩ := h n hn ψ
  have H := arc_reciprocity p a M w ψ ht hψ
  let f := (along hn ψ).mapMatrix (m := Fin r)
  let X := observed p a M w axisSite
  let Y := a.measured M w.increment
  have he : f (X * Y) = f (Yᵀ * X) := by
    rw [f.map_mul,f.map_mul]
    exact H
  apply Subtype.ext
  exact congrFun (congrFun he i) j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair
end
