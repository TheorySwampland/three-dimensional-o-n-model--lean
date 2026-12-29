module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Layer.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Guard.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Settle
import Mathlib.Tactic.Ring

/-! A half-open cube of side two to the power v leaves room for both
the rings and the pads. Its successive shells have an intact neighborhood
at the time of the first mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace

open Filter
open scoped Topology InnerProductSpace

open MeasureTheory NonGaussian Bridge Bridge.Chain
open StatisticalMechanics.PhaseDiagram
open Long.Cone.Order
open Bridge.Chain.Marks (lag)
open Scaling.Record
open Contact (Annulus clock)
open Current.Twist.Row.Aperture.Chosen (ends)
open Current.Twist.Row.Aperture.Late (tube tube_seen tube_anti)
open Prediction (observedSites)
open Relative (block)
open scoped ENNReal Classical

variable {N v j t i s n d m : ℕ} {V : Annulus}

open Critical (mem_box_norm)
open Long.Cone.Calm (onSet)
open Adaptive (axisStep ring)

def corner (v : ℕ) : Site := fun _ => -((2:ℤ)^(v-1))

def disk (v N : ℕ) := observedSites (box N) (block (corner v) v)
def panel (v N : ℕ) := observedSites (box N) (box (2^v))

theorem inside (hv : 0 < v) : block (corner v) v ⊆ box (2^(v-1)) := by
  intro y hy
  rw [Pressure.box_mem_iff]
  intro k
  have h := Adaptive.mem_block_iff.mp hy k
  unfold corner at h
  rw [show (2:ℤ)^v = 2^(v-1)*2 by rw [← pow_succ,Nat.sub_add_cancel hv]] at h
  push_cast
  omega

theorem outside (hv : 2 ≤ v) : box (2^(v-2)) ⊆ block (corner v) v := by
  intro y hy
  rw [Adaptive.mem_block_iff]
  intro k
  have h := (Pressure.box_mem_iff _ _).mp hy k
  push_cast at h
  have h₂ : (0:ℤ) < 2^(v-2) := by positivity
  unfold corner
  rw [show (2:ℤ)^v = 2^(v-2)*4 by rw [show (4:ℤ) = 2^2 by norm_num,← pow_add,Nat.sub_add_cancel hv],
    show (2:ℤ)^(v-1) = 2^(v-2)*2 by rw [← pow_succ]; congr 1; omega]
  omega

theorem covered (hv : 0 < v) (hN : 2^v ≤ N) : block (corner v) v ⊆ box N :=
  (inside hv).trans (Critical.Cut.box_subset ((Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.sub_le v 1)).trans hN))

theorem disk_val {y : ↥(box N)} (hy : y ∈ disk v N) : y.val ∈ block (corner v) v :=
  (Prediction.mem_observedSites ..).mp hy

theorem disk_mem (hv : 0 < v) : disk v N ⊆ panel v N := by
  intro y hy
  exact (Prediction.mem_observedSites ..).mpr (Critical.Cut.box_subset
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le v 1)) (inside hv (disk_val hy)))

theorem panel_ends (v N : ℕ) : onSet (panel v N) = ends v := by
  ext y
  simp [onSet,panel,ends,Current.Twist.Row.Aperture.Chosen.weight]

theorem margin {y : ↥(box N)} (hv : 0 < v) (hy : y ∈ disk v N)
    {z : Site} (hz : ‖z - y.val‖ ≤ (2:ℝ)^(v-1)) : z ∈ box (2^v) := by
  have hy' := mem_box_norm.mp (inside hv (disk_val hy))
  rw [mem_box_norm]
  push_cast at hy' ⊢
  have h₂ := norm_add_le (z-y.val) y.val
  rw [sub_add_cancel] at h₂
  rw [show (2:ℝ)^v = 2^(v-1)*2 by rw [← pow_succ,Nat.sub_add_cancel hv]]
  exact h₂.trans ((add_le_add hz hy').trans_eq (by ring))

theorem ring_sub (hv : j+2 ≤ v) (x : ↥(box N)) (hx : x ∈ disk v N) :
    ring (box N) j x ⊆ panel v N := by
  intro y hy
  refine (Prediction.mem_observedSites ..).mpr (margin (by omega) hx ?_)
  refine (Adaptive.mem_ring.mp hy).2.trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ one_le_two (by omega)

theorem axis_sub (hv : j+1 ≤ v) (hN : 2^v ≤ N) (x : ↥(box N)) (hx : x ∈ disk v N) :
    x.val + axisStep j ∈ Relative.points (panel v N) ∧
    x.val - axisStep j ∈ Relative.points (panel v N) := by
  rw [panel,Relative.Probe.lifted_points (Critical.Cut.box_subset hN)]
  have he := (Adaptive.axisStep_norm j).le.trans
    (pow_le_pow_right₀ one_le_two (show j ≤ v-1 by omega))
  exact ⟨margin (by omega) hx (by rwa [add_sub_cancel_left]),
    margin (by omega) hx (by rwa [sub_right_comm,sub_self,zero_sub,norm_neg])⟩

def strip (V : Annulus) (v i : ℕ) (r : ↥(box N) → ℝ) : Set ↥(box N) :=
  tube V i v r ∩ (disk v N : Set ↥(box N))

def shell (V : Annulus) (v i : ℕ) (r : ↥(box N) → ℝ) : Set ↥(box N) :=
  strip V v (i+1) r \ strip V v i r

theorem strip_seen (V : Annulus) (v i : ℕ) : Seen (strip (N := N) V v i) := by
  intro y
  by_cases h : y ∈ disk v N
  · simpa only [strip,Set.mem_inter_iff,Finset.mem_coe,h,and_true] using tube_seen V i v y
  · simp [strip,h]

theorem shell_seen (V : Annulus) (v i : ℕ) : Seen (shell (N := N) V v i) := by
  intro y
  exact (strip_seen V v (i+1) y).diff (strip_seen V v i y)

theorem protected_site (hi : i+1 ≤ v) (hN : 2^v ≤ N)
    {r : ↥(box N) → ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) {x : ↥(box N)}
    (hx : x ∈ shell V v i r) : Length.Linear.Clear r x.val (2^i) := by
  refine ⟨hr,hr',fun y hy => ?_,fun z hz => le_antisymm (hr' z) (not_lt.mp fun h => ?_)⟩
  · refine Critical.Cut.box_subset hN (margin (by omega) hx.1.2 ?_)
    rw [add_sub_cancel_left]
    have h := mem_box_norm.mp hy
    push_cast at h
    exact h.trans (pow_le_pow_right₀ one_le_two (by omega))
  · exact hx.2 ⟨⟨hx.1.1.1,z,hz,h⟩,hx.1.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Trace
end
