module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Spin.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Kernel.Translate

/-! Read arbitrary moving mesh points by the smooth kernel. The signed cubic action need not commute with rounding. -/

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

open Letter.Period (packetGreen packetGreenConstant packetGreen_poisson
  packet_stationary_read packetGreenConstant_read packet_posterior scalar_read_ext)
open Meet.Restart.Layer (unitTest)
open Pair (multiplySeries)
open Smooth (turn_shift turn_blend turn_posterior localProduct)


open Smooth (gridRead kernel_read open_separated)
open Metric
open Recovery.Letter.Restart.Symmetry (site point point_linear embed_site)
open Stress.Fixed.Construction.Mesh.Root (embed)

theorem moving (h : Available s) (P : Fin q → Label s) (L : Dual ℝ B)
    {x : Region q} (hx : x ∈ separated q) (w : ℕ → Mesh q)
    (ht : Tendsto (fun n => Smooth.Grid.point (width m) n (w n)) atTop (𝓝 x)) :
    Tendsto (fun n => gridRead a M L P n (w n)) atTop (𝓝 (L (kernel a M P x))) := by
  let b₀ := width m
  have hb : 1 < b₀ := by exact_mod_cast ((by norm_num : (1:ℝ) < 2).trans v.wide)
  let yn (n : ℕ) := Smooth.Grid.point b₀ n (w n)
  rw [kernel_read a M h P L hx]
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp open_separated x hx
  let K₀ := closedBall x (ε/2)
  have hK : K₀ ⊆ separated q := fun _ hz =>
    hball (mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (by linarith)))
  have hKn : ∀ᶠ n in atTop, yn n ∈ K₀ :=
    ht.eventually (closedBall_mem_nhds _ (by positivity))
  let F := gridRead a M L P
  let G := Smooth.Grid.limit b₀ F []
  have hF := h.estimates a M P L
  have hc : ContinuousAt G x :=
    (Smooth.Grid.limit_continuousOn hb open_separated hF []).continuousAt (open_separated.mem_nhds hx)
  obtain ⟨C,_,hC⟩ := Smooth.Grid.limit_grid_error hb open_separated hF
    (isCompact_closedBall x (ε/2)) hK (show 0 < (1:ℕ) by decide)
  have hd : Tendsto (fun n => dist (G (yn n)) (F n (w n))) atTop (𝓝 0) := by
    have hm : Tendsto (fun n => C * Smooth.Grid.mesh b₀ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using (Smooth.Grid.tendsto_mesh hb).const_mul C
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hm
    filter_upwards [hC,hKn] with n hn hk
    rw [dist_eq_norm]
    simpa only [G, F, yn, pow_one] using hn (w n) hk
  exact (show Tendsto (fun n => F n (w n)) atTop (𝓝 (G x)) from (hc.tendsto.comp ht).congr_dist hd)

def meshAction (g : Group3) (z : Mesh q) : Mesh q :=
  fun i => site g.1 (sites z i.1) i.2

def action (g : Group3) (x : Cloud q) : Cloud q := point g.1 ∘ x

theorem acted_grid (g : Group3) (z : Mesh q) (m n : ℕ) (i : Fin q) :
    positions (Smooth.Grid.point (width m) n (meshAction g z)) i =
      point_linear g.1 (positions (Smooth.Grid.point (width m) n z) i) := by
  have he (w : Mesh q) : positions (Smooth.Grid.point (width m) n w) i =
      ((width m:ℝ)^n)⁻¹ • embed (sites w i) := by
    funext j
    change (w (i,j):ℝ) / (width m:ℝ)^n = ((width m:ℝ)^n)⁻¹ * w (i,j)
    rw [div_eq_inv_mul]
  rw [he,he,map_smul]
  exact congrArg (_ • ·) (embed_site g.1 (sites z i))

theorem acted_tendsto (g : Group3) (x : Cloud q) (hb : 1 < width m) :
    Tendsto (fun n => Smooth.Grid.point (width m) n (meshAction g (snap m n x)))
      atTop (𝓝 (region (action g x))) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  have ht := Smooth.Grid.point_snap_tendsto hb (region x)
  have hh := (Smooth.continuous_positions i.1).continuousAt.tendsto.comp ht
  have ha := (point_linear g.1).continuous.continuousAt.tendsto.comp hh
  exact (tendsto_pi_nhds.mp ha i.2).congr fun n =>
    (congrFun (acted_grid g (snap m n x) m n i.1) i.2).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Spin
end
