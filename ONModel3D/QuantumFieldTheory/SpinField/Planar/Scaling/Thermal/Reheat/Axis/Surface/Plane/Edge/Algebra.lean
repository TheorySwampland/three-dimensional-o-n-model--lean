module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Dagger
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Position.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Matrix

/-! Joint actions, scalar multiples and algebraic operations on finite
digit readings agree with the corresponding whole-plane operators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane (Bit data block layer block_mono)
open Equator.Plane.Bridge (Config Row hit)
open Length (Band)
open NonGaussian (betaChi)
open UniqueCFT.Entropy
open scoped Topology InnerProductSpace

open Light.Edge (onRegion_trans regionHom_apply)
open Recovery.Plane.Sheet.Mirror.MatrixAction (join wave_join)
open scoped Matrix.Norms.L2Operator

attribute [local irreducible] restrict digit

variable (β : Band) {s t : Finset Bit}

set_option maxHeartbeats 1200000 in
private theorem compatible_join (hd : Disjoint s t)
    (M : Matrix (Row s) (Row s) ℂ) (N : Matrix (Row t) (Row t) ℂ)
    (T S : Whole β →L[ℂ] Whole β)
    (hT : ∀ (l : Filter ℕ) (v : Whole β),
      Tendsto (fun p => ‖Light.Edge.Coarse.act s M p (restrict β p v) -
        restrict β p (T v)‖) (mesh l) (𝓝 0))
    (hS : ∀ (l : Filter ℕ) (v : Whole β),
      Tendsto (fun p => ‖Light.Edge.Coarse.act t N p (restrict β p v) -
        restrict β p (S v)‖) (mesh l) (𝓝 0))
    (l : Filter ℕ) (v : Whole β) :
    Tendsto (fun p => ‖Light.Edge.Coarse.act (s ∪ t) (join hd M N) p (restrict β p v) -
      restrict β p ((T * S) v)‖) (mesh l) (𝓝 0) := by
  let u := S v
  let z := T u
  let R (p : Index) := restrict β p
  let A (p : Index) := Light.Edge.Coarse.act s M p
  let B (p : Index) := Light.Edge.Coarse.act t N p
  have ht := ((hS l v).const_mul ‖M‖).add (hT l u)
  simp only [mul_zero,zero_add] at ht
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [Coarse.eventually_total β l (s ∪ t)] with p hp
  change ‖Light.Edge.Coarse.act (s ∪ t) (join hd M N) p (R p v) - R p z‖ ≤
    ‖M‖*‖B p (R p v)-R p u‖ + ‖A p (R p u)-R p z‖
  rw [wave_join (p := p) hd hp M N]
  change ‖A p (B p (R p v))-R p z‖ ≤ _
  have hb : ‖A p (B p (R p v))-A p (R p u)‖ ≤ ‖M‖*‖B p (R p v)-R p u‖ := by
    rw [← map_sub]
    exact ((A p).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (Light.Edge.Coarse.act_bound M p) (norm_nonneg _))
  exact (norm_sub_le_norm_sub_add_norm_sub _ (A p (R p u)) _).trans (add_le_add_left hb _)

theorem digit_join (hd : Disjoint s t)
    (M : Matrix (Row s) (Row s) ℂ) (N : Matrix (Row t) (Row t) ℂ) :
    digit β (s ∪ t) (join hd M N) = digit β s M * digit β t N :=
  digit_unique β _ _ _ (compatible_join β hd M N _ _
    (digit_strong β s M) (digit_strong β t N))

theorem digit_sum (M : Matrix (Row s) (Row s) ℂ) :
    digit β s M = ∑ x, ∑ y, M x y • digit β s (Matrix.single x y 1) :=
  Cone.Position.action_sum β M

theorem digit_smul (z : ℂ) (M : Matrix (Row s) (Row s) ℂ) :
    digit β s (z • M) = z • digit β s M := by
  refine digit_unique β _ _ _ fun l v => ?_
  have ht := (digit_strong β s M l v).const_mul ‖z‖
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [Coarse.eventually_total β l s] with p hp
  have hw : Light.Edge.Coarse.act s (z • M) p = z • Light.Edge.Coarse.act s M p := by
    simp only [Light.Edge.Coarse.act_of_subset _ hp, ← regionHom_apply, map_smul]
  simp only [hw, _root_.smul_apply, map_smul, ← smul_sub, norm_smul]

set_option maxHeartbeats 900000 in
theorem digit_add (M N : Matrix (Row s) (Row s) ℂ) :
    digit β s (M + N) = digit β s M + digit β s N := by
  refine digit_unique β s (M + N) _ fun l x => ?_
  have h := (digit_strong β s M l x).add (digit_strong β s N l x)
  rw [zero_add] at h
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [Coarse.eventually_total β l s] with p hp
  simp only [Light.Edge.Coarse.act_of_subset _ hp, ← regionHom_apply, map_add, _root_.add_apply,
    add_sub_add_comm]
  exact norm_add_le _ _

set_option maxHeartbeats 900000 in
theorem digit_mul (M N : Matrix (Row s) (Row s) ℂ) :
    digit β s (M * N) = digit β s M * digit β s N := by
  refine digit_unique β s (M * N) _ fun l x => ?_
  let y := digit β s N x
  let z := digit β s M y
  let R (p : Index) := restrict β p
  let A (p : Index) := Light.Edge.Coarse.act s M p
  let B (p : Index) := Light.Edge.Coarse.act s N p
  have ht := ((digit_strong β s N l x).const_mul ‖M‖).add (digit_strong β s M l y)
  simp only [mul_zero, zero_add] at ht
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [Coarse.eventually_total β l s] with p hp
  have he : Light.Edge.Coarse.act s (M * N) p = A p * B p := by
    simp only [A, B, Light.Edge.Coarse.act_of_subset _ hp, ← regionHom_apply, map_mul]
  change ‖Light.Edge.Coarse.act s (M * N) p (R p x) - R p z‖ ≤
    ‖M‖ * ‖B p (R p x) - R p y‖ + ‖A p (R p y) - R p z‖
  rw [he]
  change ‖A p (B p (R p x)) - R p z‖ ≤ _
  have hb : ‖A p (B p (R p x)) - A p (R p y)‖ ≤ ‖M‖ * ‖B p (R p x) - R p y‖ := by
    rw [← map_sub]
    exact ((A p).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (Light.Edge.Coarse.act_bound M p) (norm_nonneg _))
  exact (norm_sub_le_norm_sub_add_norm_sub _ (A p (R p y)) _).trans (add_le_add_left hb _)

/-- Extending a finite matrix by the identity on additional digit sites
leaves its represented whole-plane operator unchanged. -/
theorem digit_extend (h : s ⊆ t) (M : Matrix (Row s) (Row s) ℂ) :
    digit β t ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Row t)).symm (Wave.onRegion h M)) =
      digit β s M := by
  refine digit_unique β t _ _ fun l x => ?_
  refine (digit_strong β s M l x).congr' ?_
  filter_upwards [Coarse.eventually_total β l t] with p hp
  rw [Light.Edge.Coarse.act_of_subset M (h.trans hp), Light.Edge.Coarse.act_of_subset _ hp, onRegion_trans]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge
end
