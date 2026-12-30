module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Channel.Slot
import Mathlib.Tactic.Ring

/-! The pairing at any one common energy is independent of the
higher cutoff. This lets all low output relations be checked in
the single spectrum with cutoff three. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open Selection.Return.Local
open LocalTest (regular blend)
open Band (Spectrum)
open Smooth (Available Label Region Mesh sites separated positions columnLabel output outputKernel kernel batch)
open Product (indices groupedSeries joint)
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

variable {p q : ℕ} {T : ℝ}

variable (V : Spectrum s T) (V₀ : Spectrum s 3) (P : Fin q → Label s)
    (O : Fin p → Label s) (t : QuotientRing (Fin r) a.drift M)

def block (e : ℝ) (x : Cloud q) (y : Cloud p) (n : ℕ) : B :=
  ∑ j : Band.EnergyIndex v T e,
    coefficient a M V P t x n j * kernel a M (outer V O e j) (region (origin y))

theorem expansion_sum (x : Cloud q) (y : Cloud p) (n : ℕ) :
    (t^q)^n * expansion a M V P O (smaller m n x) y =
      ∑ e ∈ Band.levels v T, block a M V P O t e x y n := by
  simp only [expansion,block,coefficient,mul_sum,mul_assoc]

variable (h : Available s) {x : Cloud q} {y : Cloud p} {e : ℝ}
include h

theorem output_change (he : e ≤ 3) (hx : Function.Injective x) (j : Band.EnergyIndex v T e) :
    outputKernel a M V j P (region x) =
      ∑ k : Band.EnergyIndex v 3 e,
        V.entry a M j ((V₀.layer e).column k) * outputKernel a M V₀ k P (region x) := by
  apply sub_eq_zero.mp
  rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro L
  rw [map_sub,sub_eq_zero,map_sum]
  have hs : region x ∈ separated _ := hx
  refine tendsto_nhds_unique (Smooth.output_tendsto a M V h j P L hs) ?_
  have hl := tendsto_finsetSum (univ : Finset (Band.EnergyIndex v 3 e)) fun k _ =>
    Smooth.output_tendsto a M V₀ h k P
      (L.comp (LinearMap.mulLeft ℝ (V.entry a M j ((V₀.layer e).column k)))) hs
  refine hl.congr fun n => ?_
  have hc (z : Test) : V.entry a M j z = ∑ k : Band.EnergyIndex v 3 e,
      V.entry a M j ((V₀.layer e).column k) * V₀.entry a M k z :=
    (V₀.dual e).compatible (a.eval M) (a.eval_tail M) le_rfl he V₀.outside V₀.inside (V.dual e) j z
  rw [Smooth.output,hc,map_sum]
  rfl

theorem head_change (hy : Function.Injective (origin y)) (W : Label s) (hw : W.energy ≤ T) :
    kernel a M (Fin.cons W O : Fin (p+1) → Label s) (region (origin y)) =
      ∑ j : Band.EnergyIndex v T W.energy, V.entry a M j (W.input 0) *
        kernel a M (outer V O W.energy j) (region (origin y)) := by
  let U : Fin (p+1) → Label s := Fin.cons W O
  have he (w : Label s) : Function.update U 0 w = Fin.cons w O := by
    funext i
    refine Fin.cases (by simp) (fun k => ?_) i
    rw [Function.update_of_ne (Fin.succ_ne_zero _)]
    rfl
  have hl := Selection.Return.Local.Response.kernel_label a M h U 0 V W hw
    (show region (origin y) ∈ separated _ from hy)
  simp only [he] at hl
  exact hl

theorem block_change (he : e ≤ 3) (hx : Function.Injective x)
    (hy : Function.Injective (origin y)) (n : ℕ) :
    block a M V P O t e x y n = block a M V₀ P O t e x y n := by
  have hu (k : Band.EnergyIndex v 3 e) :
      kernel a M (outer V₀ O e k) (region (origin y)) =
        ∑ j : Band.EnergyIndex v T e, V.entry a M j ((V₀.layer e).column k) *
          kernel a M (outer V O e j) (region (origin y)) := by
    have hl := head_change a M V O h hy (columnLabel V₀ e k) (he.trans V.cutoff)
    have h₀ : (columnLabel V₀ e k).input 0 = (V₀.layer e).column k := by
      change (V₀.layer e).normalized 0 (Pi.single k 1) = _
      rw [Band.Frame.normalized_zero,Band.Frame.synth_apply,sum_eq_single_of_mem k (mem_univ k)]
      · rw [Pi.single_eq_same,one_smul]
      · intro i _ hi
        rw [Pi.single_eq_of_ne hi]
        exact zero_smul R ((V₀.layer e).column i)
    rw [h₀] at hl
    exact hl
  unfold block coefficient
  simp only [output_change a M V V₀ P h he (smaller_inj n hx),hu,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short
end
