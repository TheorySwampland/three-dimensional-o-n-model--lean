module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Mixing.Reader
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Sensor
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
import ONModel3D.StatisticalMechanics.Stiffness.Twist.Shell
import Mathlib.Tactic.FieldSimp

/-! A single magnetic rule on the closed half-cell gives a private
spin sensor at every odd mesh. No boundary convention is needed:
integer sites never hit a half-cell face at these widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart

open Reference MeasureTheory Critical Recovery.Smooth.Exterior
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos)
open QFTInfra.Foundation

variable {A : Type} [Fintype A] {U : Reader A} {S : LatticeFamily}

def Tight (U : Reader A) : Prop :=
  ∀ a, Measurable[information (core (1/2))] (fun ω => (U.law ω).mass a)

theorem Tight.local (h : Tight U) : Mixing.Local U := by
  intro a
  refine (h a).mono (information_mono fun x hx => ?_) le_rfl
  exact le_trans hx (by norm_num : (1:ℝ)/2 ≤ 1)

theorem Tight.read (h : Tight U) (i : Site) (a : A) :
    Measurable[information (Metric.closedBall (Ball.origin i) (1/2))]
      (fun ω => (U.sensor.read ω i).mass a) := by
  suffices ht : @Measurable (Field 2) (Field 2)
      (information (Metric.closedBall (Ball.origin i) (1/2))) (information (core (1/2)))
      (fun ω => ω.comp (Reference.translate i)) from (h a).comp ht
  unfold information
  apply measurable_comap_iff.mpr
  let _ : MeasurableSpace (Field 2) := information (Metric.closedBall (Ball.origin i) (1/2))
  apply Measurable.of_eval
  intro f
  apply evaluate (U := Metric.closedBall (Ball.origin i) (1/2)) (f := Reference.translate i f.val)
  intro x hx
  rw [Reference.translate,SchwartzMap.compSubConstCLM_apply]
  refine f.property _ fun hm => hx ?_
  rw [Metric.mem_closedBall,dist_eq_norm]
  have he : Ball.origin i = fun j => (i j : ℝ) := by
    funext j
    simp [Ball.origin,Recovery.location]
  rw [he]
  exact hm

theorem half_cell (L : ℕ) (i : Site) :
    Recovery.location (mesh L) ⁻¹' Metric.closedBall (Ball.origin i) (1/2) ⊆
      (Block.tile 0 L i : Set Site) := by
  intro x hx
  rw [Set.mem_preimage,Metric.mem_closedBall,dist_eq_norm] at hx
  change x ∈ Block.tile 0 L i
  rw [Block.tile,Block.center,zero_add,Block.mem_move_box]
  have hw : 0 < (width L:ℝ) := Nat.cast_pos.mpr (width_pos _)
  have he : Recovery.location (mesh L) x - Ball.origin i =
      Recovery.location (mesh L) (x - width L • i) := by
    funext j
    change (width L:ℝ)⁻¹ * (x j:ℝ) - 1 * (i j:ℝ) =
      (width L:ℝ)⁻¹ * ((x j - width L • i j : ℤ):ℝ)
    rw [nsmul_eq_mul,Int.cast_sub,Int.cast_mul,Int.cast_natCast,one_mul]
    field_simp
  have hu : ‖Recovery.location (mesh L) (x - width L • i)‖ =
      (width L:ℝ)⁻¹ * ‖x - width L • i‖ := norm_sample_site (mesh L) _
  obtain ⟨n,hn⟩ := StatisticalMechanics.Stiffness.Twist.norm_eq_natCast (x - width L • i)
  rw [he,hu,hn,inv_mul_le_iff₀ hw,← mul_div_assoc,mul_one,le_div_iff₀ (by norm_num)] at hx
  have hm : n*2 ≤ width L := by exact_mod_cast hx
  rw [hn]
  exact Nat.cast_le.mpr (by unfold width at hm; omega)

def sensor (h : Tight U) (hS : IsRawField S) (z : Spacing → Spacing) (L : ℕ) :
    Recovery.Letter.Sensor A 0 L where
  read σ := U.sensor.read ((z (mesh L)).val • S (mesh L) σ)
  measurable i a := (U.sensor.measurable i a).comp (lattice_scaled hS z (mesh L)).1
  support i a := fun _ _ he => local_lattice hS z (mesh L) (h.read i a)
    fun x hx => he x (half_cell L i hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart
