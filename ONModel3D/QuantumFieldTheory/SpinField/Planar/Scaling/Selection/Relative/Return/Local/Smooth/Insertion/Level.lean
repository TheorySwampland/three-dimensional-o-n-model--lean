module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Insertion.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Neutral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Column.Definition

/-! The centered neutral insertion has no part below energy three. Its part at
energy three is a label, and the rest starts at a strictly higher energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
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
local notation "b" => (width m:ℝ)

open Letter.Packet.Field.Low (Outer)

variable {T : ℝ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    (w : Letter.Period.Neutral s)

private def toLow (he : Outer v) (V : Spectrum s 3) (d : ℝ) : Level s he d where
  column := (V.layer d).column
  increment := (V.layer d).increment
  base := (V.layer d).base
  normal i j := by
    have h := (V.layer d).normal i j
    rwa [Band.energy_readings_three he] at h
  zero := (V.layer d).zero
  motion := (V.layer d).motion

private def toLowRows (he : Outer v) (V : Spectrum s 3) (d : ℝ) : Projection (toLow he V d) where
  row := (V.dual d).row
  base i x := by
    have h := (V.dual d).base i x
    rwa [Band.energy_readings_three he] at h
  exact_column := (V.dual d).exact_column
  motion := (V.dual d).motion

private theorem low_above (he : Outer v) (V : Spectrum s 3) (j : Fin r) :
    V.Above a M 3 (w.centered j) :=
  fun e h i => (toLowRows he V e).lower a M w (V.inside.low le_rfl) h i j

theorem centered_above (V : Spectrum s T) (j : Fin r) : V.Above a M 3 (w.centered j) := by
  obtain ⟨W⟩ := Band.spectrum s le_rfl (V.outside.restrict V.cutoff) (V.inside.restrict V.cutoff)
  exact (low_above a M w (V.outside.low V.cutoff) W j).enlarge le_rfl V

/-- The centered insertion without its part at energy three. -/
def insertionTail (j : Fin r) : Test :=
  w.centered j - (Band.lowRows p).operator (w.centered j)

private theorem tail_row (i : Band.EnergyIndex v 3 3) (j : Fin r) :
    (Band.lowRows p).row i (insertionTail p w j) = 0 := by
  rw [insertionTail,map_sub,(Band.lowRows p).read_project,sub_self]

private theorem tail_low (V : Spectrum s 3) (j : Fin r) {e : ℝ} (h : e ≤ 3)
    (i : Band.EnergyIndex v 3 e) : V.entry a M i (insertionTail p w j) = 0 := by
  rcases h.lt_or_eq with h | rfl
  · have h₁ := low_above a M w he V j e h i
    have h₂ : V.entry a M i ((Band.lowRows p).operator (w.centered j)) = 0 := by
      rw [Band.Rows.apply,Band.Spectrum.entry,map_sum,map_sum]
      refine sum_eq_zero fun k _ => ?_
      rw [map_smul,(V.dual e).distinct (Band.ofLow z) h.ne,smul_zero,map_zero]
    rw [insertionTail,Band.Spectrum.entry,map_sub,map_sub]
    exact (congrArg₂ (·-·) h₁ h₂).trans (sub_zero _)
  · refine ((Band.lowRows p).compatible (a.eval M) (a.eval_tail M) le_rfl le_rfl
      V.outside V.inside (V.dual 3) i _).trans (sum_eq_zero fun k _ => ?_)
    rw [tail_row,map_zero,mul_zero]

theorem tail_above (h : Available s) : ∃ γ : ℝ, 3 < γ ∧ γ ≤ 4 ∧
    ∀ {T : ℝ} (V : Spectrum s T) (j : Fin r), V.Above a M γ (insertionTail p w j) := by
  obtain ⟨V₃⟩ := h.2 3 le_rfl
  obtain ⟨V₄⟩ := h.2 4 (by norm_num)
  let E := insert 4 ((Band.levels v 4).filter fun e => 3 < e)
  have hE : E.Nonempty := ⟨4,mem_insert_self _ _⟩
  let γ := E.min' hE
  have hγ : γ ∈ E := E.min'_mem hE
  have h₃ : 3 < γ := by
    rcases mem_insert.mp hγ with h | h
    · rw [h]
      norm_num
    · exact (mem_filter.mp h).2
  have h₄ : γ ≤ 4 := E.min'_le _ (mem_insert_self _ _)
  refine ⟨γ,h₃,h₄,fun V j => Band.Spectrum.Above.enlarge (V := V₄) (fun e he' i => ?_) h₄ V⟩
  by_cases hd : e ≤ 3
  · refine ((V₃.dual e).compatible (a.eval M) (a.eval_tail M) le_rfl hd
      V₃.outside V₃.inside (V₄.dual e) i _).trans (sum_eq_zero fun k _ => ?_)
    exact mul_eq_zero_of_right _ (tail_low a M p w V₃ j hd k)
  · exact (not_lt_of_ge (E.min'_le _ (mem_insert_of_mem
      (mem_filter.mpr ⟨Band.level_mem i,lt_of_not_ge hd⟩))) he').elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth
end
