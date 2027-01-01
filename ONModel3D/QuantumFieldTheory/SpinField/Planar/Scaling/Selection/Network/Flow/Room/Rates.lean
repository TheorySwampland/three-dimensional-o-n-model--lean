module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Margins
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Seam
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Edge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single upper threshold covers all renormalizations in the response. It depends on the scales and the finite template geometry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Real (exp log)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Volume (unitVolume unitVolume_pos)
open Filter
open scoped Classical

variable {A B C D E K L M R r d a c ε : ℝ} {k l m n i j : ℕ} {q s : Sphere}
    {u v w : Family}
variable {κ : Type} {F : Frame κ} {b : Fin F.ends.count} {z : Fin w.1}
variable {N : Tuning κ}
open scoped Topology

def capSize (F : Frame κ) : ℕ :=
  ∑ i, ((F.ends.inner i).size + (F.ends.outer i).size)

theorem inner_size (F : Frame κ) (i : Fin F.ends.count) :
    (F.ends.inner i).size ≤ capSize F :=
  (Nat.le_add_right _ _).trans
    (Finset.single_le_sum (f := fun j => (F.ends.inner j).size + (F.ends.outer j).size)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

theorem outer_size (F : Frame κ) (i : Fin F.ends.count) :
    (F.ends.outer i).size ≤ capSize F :=
  (Nat.le_add_left _ _).trans
    (Finset.single_le_sum (f := fun j => (F.ends.inner j).size + (F.ends.outer j).size)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

def spotFee (F : Frame κ) (N : Tuning κ) :=
  1 + fee F.ratio.val 1 (extent F N) (reduction F N)

def refineFee (F : Frame κ) (N : Tuning κ) :=
  N.depth * (1 + fee F.ratio.val 1 1 (F.finer N.finer).val⁻¹)

def coreFee (B a : ℝ) (m : ℕ) :=
  1 + fee B 1 1 (1/(1/B)) + (2 + (fee B m 4 (4/(a/B)) + 2))

def heavyCost (F : Frame κ) (p : Hulled) :=
  F.hulled.amp p * expense F.ratio.val p.1.2 * exp (max 0 (F.hulled.size p))

structure Rates (F : Frame κ) (N : Tuning κ) (m : ℕ) (K : ℝ) : Prop where
  one : 1 ≤ K
  drop : Bill.limit F.ratio.val F.cost 1 1 1 ≤ K
  seam : Bill.limit F.ratio.val F.cost 1 (seamFee F.ratio.val 1 (1/8)) (seamItems 1) ≤ K
  divide : Bill.limit F.ratio.val F.cost 1 (seamFee F.ratio.val m (F.ends.unit.val/8)) (seamItems m) ≤ K
  insert : Bill.limit F.ratio.val F.cost (F.ratio.val^3) (armCost F m) (1+m+3) ≤ K
  product : Bill.limit F.ratio.val F.cost (F.ratio.val^3) (1+(armCost F m+2)) (1+(1+m+3+1)) ≤ K
  refinePrice : Bill.limit F.ratio.val F.cost ((F.finer N.finer).val⁻¹^N.depth) (refineFee F N) 0 ≤ K
  spot : Bill.limit F.ratio.val F.cost 1 (spotFee F N) 2 ≤ K
  capSpot : Bill.limit F.ratio.val F.cost 1 (spotFee F N + fee F.ratio.val m 4 (4/F.ends.unit.val)) (2+m) ≤ K
  bulk : (reduction F N)^3 * bulkFee F.ratio.val (extent F N) ≤ K
  ball : (extent F N * reduction F N)^3 * unitVolume * (extent F N)^3 ≤ K
  husk : Bill.limit F.ratio.val F.cost 1 (Line.innerCost F.ratio.val 1 1 (F.finer N.soft).val) (1+1+3) ≤ K
  stem : Bill.limit F.ratio.val F.cost 1 (armCost F m) (1+m+3) ≤ K
  wrap : Bill.limit F.ratio.val F.cost 1 2 2 ≤ K
  shells : Bill.limit F.ratio.val F.cost 1 (2+2) (2+1) ≤ K
  crown : Bill.limit F.ratio.val F.cost 1 (Line.outerCost F.ratio.val m 4 F.ends.unit.val) (1+m+2) ≤ K
  vacant : Bill.limit F.ratio.val F.cost 1 (Line.outerCost F.ratio.val m 4 F.ends.unit.val+2) (1+m+2+1) ≤ K
  core : Bill.limit F.ratio.val F.cost 1 (coreFee F.ratio.val F.ends.unit.val m) (2+(2+(m+1))) ≤ K
  cap : Bill.limit F.ratio.val F.cost 1 (1+fee F.ratio.val m 4 (4/F.ends.unit.val)) (1+m) ≤ K
  hull : Bill.limit F.ratio.val F.cost 1 (1+fee F.ratio.val (m+1) (4*F.period^N.margin) ((4*F.period^N.margin)/F.ends.unit.val)) (1+(m+1)) ≤ K
  shelter : Bill.limit F.ratio.val F.cost 1 (fee F.ratio.val 1 (F.period^N.margin) 1) 1 ≤ K
  size : (m:ℝ) ≤ K
  standard : heavyCost F (Motor.standard F N) ≤ K
  facing : ∀ i, heavyCost F (Motor.facing F N i) ≤ K

set_option maxHeartbeats 800000 in
theorem rates (F : Frame κ) (N : Tuning κ) (m : ℕ) :
    ∀ᶠ K : ℝ in atTop, Rates F N m K := by
  have hf : ∀ᶠ K : ℝ in atTop, ∀ i, heavyCost F (Motor.facing F N i) ≤ K :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  filter_upwards [
    eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (Bill.limit F.ratio.val F.cost 1 1 1),
    eventually_ge_atTop (Bill.limit F.ratio.val F.cost 1 (seamFee F.ratio.val 1 (1/8)) (seamItems 1)),
    eventually_ge_atTop (Bill.limit F.ratio.val F.cost 1 (seamFee F.ratio.val m (F.ends.unit.val/8)) (seamItems m)),
    eventually_ge_atTop (Bill.limit F.ratio.val F.cost (F.ratio.val^3) (armCost F m) (1+m+3)),
    eventually_ge_atTop (Bill.limit F.ratio.val F.cost (F.ratio.val^3) (1+(armCost F m+2)) (1+(1+m+3+1))),
    eventually_ge_atTop (Bill.limit F.ratio.val F.cost ((F.finer N.finer).val⁻¹^N.depth) (refineFee F N) 0),
    eventually_ge_atTop (Bill.limit F.ratio.val F.cost 1 (spotFee F N) 2),
    eventually_ge_atTop (Bill.limit F.ratio.val F.cost 1 (spotFee F N + fee F.ratio.val m 4 (4/F.ends.unit.val)) (2+m)),
    eventually_ge_atTop ((reduction F N)^3 * bulkFee F.ratio.val (extent F N)),
    eventually_ge_atTop ((extent F N * reduction F N)^3 * unitVolume * (extent F N)^3),
    eventually_ge_atTop (Bill.limit F.ratio.val F.cost 1 (Line.innerCost F.ratio.val 1 1 (F.finer N.soft).val) (1+1+3)),
    eventually_ge_atTop (Bill.limit F.ratio.val F.cost 1 (armCost F m) (1+m+3)),
    eventually_ge_atTop (Bill.limit F.ratio.val F.cost 1 2 2),
    eventually_ge_atTop (Bill.limit F.ratio.val F.cost 1 (2+2) (2+1)),
    eventually_ge_atTop (Bill.limit F.ratio.val F.cost 1 (Line.outerCost F.ratio.val m 4 F.ends.unit.val) (1+m+2)),
    eventually_ge_atTop (Bill.limit F.ratio.val F.cost 1 (Line.outerCost F.ratio.val m 4 F.ends.unit.val+2) (1+m+2+1)),
    eventually_ge_atTop (Bill.limit F.ratio.val F.cost 1 (coreFee F.ratio.val F.ends.unit.val m) (2+(2+(m+1)))),
    eventually_ge_atTop (Bill.limit F.ratio.val F.cost 1 (1+fee F.ratio.val m 4 (4/F.ends.unit.val)) (1+m)),
    eventually_ge_atTop (Bill.limit F.ratio.val F.cost 1 (1+fee F.ratio.val (m+1) (4*F.period^N.margin) ((4*F.period^N.margin)/F.ends.unit.val)) (1+(m+1))),
    eventually_ge_atTop (Bill.limit F.ratio.val F.cost 1 (fee F.ratio.val 1 (F.period^N.margin) 1) 1),
    eventually_ge_atTop (m:ℝ),
    eventually_ge_atTop (heavyCost F (Motor.standard F N)),
    hf] with K h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 ht
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
