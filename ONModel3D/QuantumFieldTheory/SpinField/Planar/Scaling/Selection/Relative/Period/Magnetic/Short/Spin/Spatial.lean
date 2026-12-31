module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Spin.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Spin.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Spin.Cube
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Channel.Even

/-! The cubic spatial rotation acts on the complete spectral output of each magnetic word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Spin

open Critical hiding halfTurn
open Reference Reference.Action Reference.Action.Series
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

variable {q : ℕ} {T : ℝ}

open Stress.Fusion.Odd (Full)
open Equator.Rigid (normalizedKernel)
open Letter.Packet.Field.Annulus.Symmetry (halfTurn)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue residue_nil)
open Recovery.Letter.Restart.Symmetry (Group3)
open Band (EnergyIndex energyReadings cut)
open Smooth (turn turnMatrix turn_entry)

variable (V : Spectrum s 3) (p : Seed v) {α e : ℝ}

local notation "ρ" => residue a.drift M a.experiment.zero
local notation "I" => EnergyIndex v 3 e
local notation "D" => EnergyIndex v 3 Δ
local notation "K" => normalizedKernel Q

open Smooth (localProduct)


open Metric
open Smooth (open_separated)
open Recovery.Letter.Restart.Symmetry (point)

theorem moving_output (h : Available s) (i : I) (P : Fin q → Label s) (L : Dual ℝ B)
    {x : Region q} (hx : x ∈ separated q) (w : ℕ → Mesh q)
    (ht : Tendsto (fun n => Smooth.Grid.point (width m) n (w n)) atTop (𝓝 x)) :
    Tendsto (fun n => L (output a M V i P n (w n))) atTop (𝓝 (L (outputKernel a M V i P x))) := by
  let b₀ := width m
  let yn (n : ℕ) := Smooth.Grid.point b₀ n (w n)
  have hb : 1 < b₀ := by exact_mod_cast ((by norm_num : (1:ℝ) < 2).trans v.wide)
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp open_separated x hx
  let K₀ := closedBall x (ε/2)
  have hK : K₀ ⊆ separated q := fun _ hz =>
    hball (mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (by linarith)))
  have hKn : ∀ᶠ n in atTop, yn n ∈ K₀ :=
    ht.eventually (closedBall_mem_nhds _ (by positivity))

  let F (n : ℕ) (z : Mesh q) := L (output a M V i P n z)
  let G (x : Region q) := L (outputKernel a M V i P x)
  have hc : ContinuousAt G x :=
    (Smooth.output_smooth a M V h i P L).continuousOn.continuousAt (open_separated.mem_nhds hx)
  obtain ⟨C,_,hC⟩ := Smooth.output_rapid a M V h i P L
    (isCompact_closedBall x (ε/2)) hK 1
  have hd : Tendsto (fun n => dist (G (yn n)) (F n (w n))) atTop (𝓝 0) := by
    have hm : Tendsto (fun n => C * Smooth.Grid.mesh b₀ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using (Smooth.Grid.tendsto_mesh hb).const_mul C
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hm
    filter_upwards [hC,hKn] with n hn hk
    rw [dist_eq_norm,Real.norm_eq_abs]
    simpa only [G, F, yn, pow_one] using hn (w n) hk
  exact (show Tendsto (fun n => F n (w n)) atTop (𝓝 (G x)) from (hc.tendsto.comp ht).congr_dist hd)

theorem spatial_grid (he : e ≤ 3) (i : I) (g : Group3)
    (P P' : Fin q → Label s) (t : Fin q → B)
    (ht : ∀ i n, Scaled a M (t i) (turn v r g ((P i).input n)) ((P' i).input n))
    (n : ℕ) (z : Mesh q) :
    ∑ j : I, rotate a M V e g i j * output a M V j P n z =
      (∏ l, t l) * output a M V i P' n (meshAction g z) := by
  simp only [rotate,Matrix.of_apply,output]
  rw [← turn_entry a M g V he,Selection.Return.Local.Response.turn_iterate]
  exact product_cube a M g P P' t ht n z
    (((V.dual e).row i).comp ((Selection.Return.Local.posterior s)^n))

theorem output_spatial (h : Available s) (he : e ≤ 3) (g : Group3)
    (P P' : Fin q → Label s) (t : Fin q → B)
    (ht : ∀ i n, Scaled a M (t i) (turn v r g ((P i).input n)) ((P' i).input n))
    {x : Cloud q} (hx : Function.Injective x) :
    (rotate a M V e g).mulVec (fun j => outputKernel a M V j P (region x)) =
      (∏ i, t i) • (fun j => outputKernel a M V j P' (region (action g x))) := by
  funext i
  change ∑ j : I, rotate a M V e g i j * outputKernel a M V j P (region x) =
    (∏ l, t l) * outputKernel a M V i P' (region (action g x))
  apply sub_eq_zero.mp
  rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro L
  rw [map_sub,sub_eq_zero,map_sum]
  have hs : region x ∈ separated q := hx
  have hy : region (action g x) ∈ separated q := (point g.1).injective.comp hx
  have hb : 1 < width m := by exact_mod_cast ((by norm_num : (1:ℝ) < 2).trans v.wide)
  have hl := tendsto_finsetSum (univ : Finset I) fun j _ =>
    Smooth.output_tendsto a M V h j P (L.comp (LinearMap.mulLeft ℝ (rotate a M V e g i j))) hs
  refine tendsto_nhds_unique hl
    ((moving_output a M V h i P' (L.comp (LinearMap.mulLeft ℝ (∏ l, t l))) hy _ (acted_tendsto g x hb)).congr
      fun n => ?_)
  exact (congrArg L (spatial_grid a M V he i g P P' t ht n (snap m n x)).symm).trans
    (map_sum L _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Spin
end
