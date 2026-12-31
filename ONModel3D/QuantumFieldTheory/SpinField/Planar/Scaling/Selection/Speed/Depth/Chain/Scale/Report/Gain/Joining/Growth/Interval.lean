module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Inspection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Record
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Positivity

/-! Use one terminal annulus per fine translate, regardless of the number of
intermediate layers. A full block contains exactly one translate per site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth

open Filter Finset MeasureTheory Reference Carrier
open Meet.Reading (Hilbert)
open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extent width_extent)
open History (Stage)
open Carrier.Balance (Book)
open Joining.Projection (Bounds Adjoint)
open Recovery.Letter.Restart.Symmetry (Group3)
open Tier (Slim Respects)
open Real (exp)
open scoped Classical Topology

variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m i j k L₀ : ℕ} {a : Bounds} {K : Channel (width m) A}
    {r : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A} {G : Book (Word A m) U}
    {s : List (Stage (Word A m × U))} {t : Carrier.Balance.Track A r J b G}
    {β : Group3 →* Equiv.Perm A} {d D c C : ℝ}
    (x : Passage.Process β a t s)

open Joining.Projection (adjoint_exists endRate endCost endRate_pos)
open Meet.Restart.Layer (translate)

variable {x}

theorem interval (hs : Shielded x c C) (hc : 0 < c) (hC : 0 ≤ C) (hk : 2 ≤ k)
    (hd : 0 < d) {V : Hilbert (x.law i)} (hv : Slim (x.strict i) (2*k) d D V) (n : ℕ) :
    Slim (x.strict (i+n+1)) k (endRate k c d)
      (endCost k c C d D * (width m : ℝ)^(3*(n+1))) (forward x i (i+n+1) V) := by
  have hr := reports x i n
  have ha := adjoint x i n V
  let S := box (extent m n)
  choose F hF _ using fun z : ↥S => adjoint_exists hr (x.fit i).fine (x.fit (i+n+1)).fine
    (translate (x.fit i).fine z.val V)
  have hbound (z : ↥S) : Slim (x.strict (i+n+1)) k (endRate k c d) (endCost k c C d D) (F z) := by
    have he := (hF z).endpoints (K := kernel x i n) (b := id) (c := c) (C := C)
      hr (fun _ _ => rfl) (hs i n) z.property
    exact he.slim_shift hc hC hd hk hv
  rw [split_block ha (x.strict _) F hF]
  refine (Slim.sum (E := fun _ => endCost k c C d D) (by omega : 1 ≤ k)
    univ (fun z _ => hbound z)).mono le_rfl (le_of_eq ?_)
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_comm]
  have hsize : (S.card : ℝ) = (width (extent m n) : ℝ)^3 := by
    rw [StatisticalMechanics.PhaseDiagram.Pressure.box_card,Nat.cast_pow]
    rfl
  rw [hsize,width_extent,Nat.cast_pow,← pow_mul,Nat.mul_comm (n+1)]

/-- Uniform cost per starting vector and per site, including an empty interval. -/
theorem forward_slim (hs : Shielded x c C) (hc : 0 < c) (hC : 0 ≤ C) (hk : 2 ≤ k)
    (hd : 0 < d) {V : Hilbert (x.law i)} (hv : Slim (x.strict i) (2*k) d D V) (h : i ≤ j) :
    Slim (x.strict j) k (min d (endRate k c d))
      (max D (endCost k c C d D) * (width m : ℝ)^(3*(j-i))) (forward x i j V) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  cases n with
  | zero =>
    rw [Nat.add_zero,forward_self,Nat.sub_self,mul_zero,pow_zero,mul_one]
    exact (Balance.slim_lower hv (by omega) (by omega : k ≤ 2*k)).mono
      (min_le_left _ _) (le_max_left _ _)
  | succ n =>
    rw [Nat.add_sub_cancel_left]
    exact (interval hs hc hC hk hd hv n).mono (min_le_right _ _)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth
end
