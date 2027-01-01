module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Descendant.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mode.Core
import Mathlib.Tactic.Linarith

/-! Uniqueness of the heated real row from its primary readings and
the vanishing rule for the three compressed translations. All times
are propagated together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Descendant

open Critical Filter
open Stress.Insertion.Radial
open Stress.Multiple.Expansion (modes)
open Thermal.Infrared.Energy (tendsto_flow cut_mem)
open Equator.Rigid (normalizedKernel)
open Selection.Letter.Packet.Field.Radial (System)
open scoped RealInnerProductSpace Topology

variable {Q : FieldLaw 2} {Δ p d r : ℝ} (s : System Q Δ)
local notation "K₁" => Stress.magneticExtension (normalizedKernel Q)
local notation "E" => Space K₁ Δ
variable {x y z : Space (Stress.magneticExtension (normalizedKernel Q)) Δ}
open Selection.Letter.Packet.Field.Annulus.Symmetry (eigen mem_eigen eigen_finite)
open Thermal.Infrared.Energy (commute_projection)
open Thermal.Reheat.Axis.Scalar.Curl (raised_eigen)
variable {U : Submodule ℝ (Space (Stress.magneticExtension (normalizedKernel Q)) Δ)}
    {w : ℝ → Space (Stress.magneticExtension (normalizedKernel Q)) Δ}

include s in
theorem zero (h : Heat U) (hw : ∀ t, w t ∈ U) (hz : PrimaryZero U w)
    (hr : Regular r) (ha : Ascends w hr) : ∀ t, w t = 0 := by
  have hf (n : ℕ) : Vanishes w ((n:ℝ)-1) := by
    induction n with
    | zero =>
      intro t z hv
      refine on_band s ?_ hv
      intro d hd
      have hu := hd.2
      rw [Nat.cast_zero] at hu
      exact False.elim (by linarith only [hu,hd.1])
    | succ n ih =>
      rw [Nat.cast_succ,add_sub_right_comm]
      exact advance s h hw hz hr ha ih
  intro t
  apply exhaust s
  intro p z hv
  obtain ⟨n,hn⟩ := exists_nat_gt (p+1)
  exact hf n t z (band_mono (le_sub_iff_add_le.mpr hn.le) hv)

include s in
theorem whole (hz : ∀ t d, ∀ v : Primary K₁ Δ d, ⟪w t,v.val⟫ = 0)
    (hr : Regular r) (ha : Ascends w hr) : ∀ t, w t = 0 :=
  zero s (U := ⊤) ⟨isClosed_univ,fun _ _ _ _ => trivial⟩
    (fun _ => trivial) (fun t d v _ => hz t d v) hr ha

open Selection.Letter.Packet.Field.Plane.Vertex (Joint)

theorem core_heat {c : ℝ} (h : Joint Q) (a : Scalar.Law Q c Δ) :
    Heat (Mode.core s c) :=
  ⟨Mode.closed s c,fun _ ht _ hx => Mode.stable s h a ht hx⟩

theorem core {c : ℝ} (h : Joint Q) (a : Scalar.Law Q c Δ)
    (hw : ∀ t, w t ∈ Mode.core s c) (hz : PrimaryZero (Mode.core s c) w)
    (hr : Regular r) (ha : Ascends w hr) : ∀ t, w t = 0 :=
  zero s (core_heat s h a) hw hz hr ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Descendant
end
