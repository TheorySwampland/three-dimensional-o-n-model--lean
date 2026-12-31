module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Control.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Path.Size
public import Mathlib.Topology.Baire.CompleteMetrizable

/-! Absolute decay along every orbit gives one bound for the entire time sum on all regular inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap unitTest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet)
open Module MvPowerSeries Finset Filter
open LocalTest (regular blend)
open Selection.Return.Local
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

open Letter.Packet (Absolute)
open Letter.Period.Local.Control
open Meet.Reading Meet.Reading.Orbit Meet.Reading.Orbit.Moment

variable {T : ℕ → Module.End ℝ (regular v.fixed)} {k p : ℕ}

def bill (T : ℕ → Module.End ℝ (regular v.fixed)) (k p : ℕ) (x : regular v.fixed) :=
  ∑' i, size v.fixed k p (T i x).val

theorem sub_bill (ha : ∀ x, Absolute fun n => T n x) (k : ℕ) (hp : 2 ≤ p)
    (x y : regular v.fixed) :
    bill T k p (x-y) ≤ bill T k p x + bill T k p y := by
  unfold bill
  rw [← (ha x k p hp).tsum_add (ha y k p hp)]
  refine (ha (x-y) k p hp).tsum_le_tsum (fun n => ?_) ((ha x k p hp).add (ha y k p hp))
  rw [map_sub]
  exact size_sub _ hp _ _

theorem smul_bill (T : ℕ → Module.End ℝ (regular v.fixed)) (k p : ℕ) (c : ℝ)
    (x : regular v.fixed) : bill T k p (c • x) = ‖c‖ * bill T k p x := by
  simp only [bill,map_smul,size_smul,tsum_mul_left]

theorem closed_bill (ha : ∀ x, Absolute fun n => T n x) (k : ℕ) (hp : 2 ≤ p)
    (hc : ∀ i, Bound fun y => ‖(T i y).val‖) {x : ℕ → regular v.fixed} (hx : Absolute x)
    (b : ℝ) : IsClosed {c : Scalars | bill T k p (combine hx c) ≤ b} := by
  let Y (i) := (T i).comp (combine hx)
  have hC (i) : Continuous fun c => (Y i c).val :=
    limit_continuous (T := T i) (U := fun _ => T i) (fun _ => hc i)
      (fun _ => tendsto_const_nhds) hx
  have he : {c : Scalars | bill T k p (combine hx c) ≤ b} =
      ⋂ N : ℕ, ⋂ J : ℕ, {c | ∑ i ∈ range N, ∑ j ∈ range J, price v.fixed k p (Y i c).val j ≤ b} := by
    ext c
    simp only [Set.mem_iInter,Set.mem_ofPred_eq]
    have hi := ha (combine hx c) k p hp
    constructor
    · intro h N J
      refine le_trans (sum_le_sum fun i _ => ?_) ((hi.sum_le_tsum (range N)
        (fun _ _ => size_nonneg ..)).trans h)
      exact ((total v.fixed k p hp (Y i c)).summable.sum_le_tsum (range J)
        (fun _ _ => price_nonneg ..)).trans_eq (total v.fixed k p hp (Y i c)).tsum_eq
    intro h
    refine le_of_tendsto' hi.hasSum.tendsto_sum_nat fun N => ?_
    exact le_of_tendsto' (tendsto_finsetSum (range N)
      (fun i _ => (total v.fixed k p hp (Y i c)).tendsto_sum_nat)) (h N)
  rw [he]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_price v.fixed j k p (by omega)).comp (hC i)) continuous_const

theorem bound_bill (ha : ∀ x, Absolute fun n => T n x)
    (hc : ∀ i, Bound fun y => ‖(T i y).val‖) (k : ℕ) (hp : 2 ≤ p) :
    Bound (bill T k p) := by
  refine of_absolute (smul_bill T k p) ?_
  intro x hx
  let S₀ (n : ℕ) := {c : Scalars | bill T k p (combine hx c) ≤ n}
  have hcl (n : ℕ) : IsClosed (S₀ n) := closed_bill ha k hp hc hx _
  have hcov : (⋃ n, S₀ n) = Set.univ := by
    refine Set.eq_univ_of_forall fun c => ?_
    obtain ⟨n,hn⟩ := exists_nat_ge (bill T k p (combine hx c))
    exact Set.mem_iUnion.mpr ⟨n,hn⟩
  obtain ⟨n,u,hu⟩ := nonempty_interior_of_iUnion_of_closed hcl hcov
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu)
  let t := r/2
  have ht : 0 < t := half_pos hr
  refine ⟨((n:ℝ)+n)/t,fun j => ?_⟩
  have hm : u+t • point j ∈ Metric.ball u r := by
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.le]
    exact (mul_le_of_le_one_right ht.le (point_norm j)).trans_lt (half_lt_self hr)
  have h₁ : bill T k p (combine hx (u+t • point j)) ≤ n := hb hm
  have h₂ : bill T k p (combine hx u) ≤ n := interior_subset hu
  have h₃ := (sub_bill ha k hp _ _).trans (add_le_add h₁ h₂)
  rw [map_add,map_smul,add_sub_cancel_left,smul_bill,Real.norm_of_nonneg ht.le,combine_point] at h₃
  rwa [le_div_iff₀' ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
