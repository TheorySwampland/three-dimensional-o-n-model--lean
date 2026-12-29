module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Output.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Kernel.Assemble
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Dilation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Dilation

/-! The output coordinates of a pair or of any separated cluster are
smooth functions of the positions. Dilation acts on the output band by its
transfer matrix and on every input label by one step. -/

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

variable {q : ℕ} {T d : ℝ} (V : Spectrum s T)

def outputKernel (i : Band.EnergyIndex v T d) (P : Fin q → Label s) (x : Region q) : B :=
  let _ := Letter.Scalar.finite_ring a.drift M
  assemble (output a M V i P) (width m) x

private theorem width_one_lt (v : Model Q Δ m A) : 1 < width m := by
  exact_mod_cast ((by norm_num : (1:ℝ) < 2).trans v.wide)

theorem output_assembles (h : Available s) (i : Band.EnergyIndex v T d) (P : Fin q → Label s) :
    Assembles (output a M V i P) (width m) :=
  fun L => output_estimates a M V P L h i

theorem output_tendsto (h : Available s) (i : Band.EnergyIndex v T d) (P : Fin q → Label s)
    (L : Dual ℝ B) {x : Region q} (hx : x ∈ separated q) :
    Tendsto (fun n => L (output a M V i P n (Grid.snap (width m) n x))) atTop
      (𝓝 (L (outputKernel a M V i P x))) := by
  let _ := Letter.Scalar.finite_ring a.drift M
  exact (output_assembles a M V h i P).tendsto (width_one_lt v) L hx

theorem output_smooth (h : Available s) (i : Band.EnergyIndex v T d) (P : Fin q → Label s)
    (L : Dual ℝ B) :
    ContDiffOn ℝ (⊤:ℕ∞) (fun x => L (outputKernel a M V i P x)) (separated q) := by
  let _ := Letter.Scalar.finite_ring a.drift M
  exact (output_assembles a M V h i P).smooth (width_one_lt v) L

theorem output_rapid (h : Available s) (i : Band.EnergyIndex v T d) (P : Fin q → Label s)
    (L : Dual ℝ B) {K : Set (Region q)} (hK : IsCompact K) (hd : K ⊆ separated q) (N : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ z, Grid.point (width m) n z ∈ K →
      |L (outputKernel a M V i P (Grid.point (width m) n z)) - L (output a M V i P n z)| ≤
        C*(Grid.mesh (width m) n)^N := by
  let _ := Letter.Scalar.finite_ring a.drift M
  exact (output_assembles a M V h i P).rapid (width_one_lt v) L hK hd N

theorem output_advance (i : Band.EnergyIndex v T d) (P : Fin q → Label s) (n : ℕ) (z : Mesh q) :
    output a M V i (fun k => (P k).advance) (n+1) z = b^(-d) • (output a M V i P n z +
      ∑ j, a.eval M ((V.layer d).increment i j) * output a M V j P n z) := by
  have he : batch (fun k => (P k).advance) (n+1) = batch P n :=
    funext fun k => (P k).advance_input n
  rw [output,he,pow_succ',mul_apply_eq_comp,V.motion]
  rfl

theorem output_dilation (h : Available s) (i : Band.EnergyIndex v T d) (P : Fin q → Label s)
    {x : Region q} (hx : x ∈ separated q) :
    outputKernel a M V i (fun k => (P k).advance) x =
      b^(-d) • (outputKernel a M V i P (b • x) +
        ∑ j, a.eval M ((V.layer d).increment i j) * outputKernel a M V j P (b • x)) := by
  have hx' : b • x ∈ separated q := dilation_separated (m := m) hx
  apply sub_eq_zero.mp
  rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro L
  rw [map_sub,sub_eq_zero]
  have hl := (output_tendsto a M V h i (fun k => (P k).advance) L hx).comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique hl
  have hs (j) := output_tendsto a M V h j P
    (L.comp (LinearMap.mulLeft ℝ (a.eval M ((V.layer d).increment i j)))) hx'
  have hr := ((output_tendsto a M V h i P L hx').add
    (tendsto_finsetSum univ fun j _ => hs j)).const_mul (b^(-d))
  simp only [LinearMap.comp_apply,LinearMap.mulLeft_apply,← map_sum,← map_add,← smul_eq_mul,
    ← map_smul] at hr
  refine hr.congr fun n => ?_
  simp only [Function.comp_apply,output_advance,snap_dilation,smul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth
end
