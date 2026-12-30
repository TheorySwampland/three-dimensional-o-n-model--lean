module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Separate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Bound

/-! Place one actual centered bond next to a magnetic dipole. The
dipole endpoints range over independent windows and the two readings
use the same centering at the temperature of the row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Mark

open Critical Finset MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open Stress Stress.Fixed
open Detect (prediction Row)
open Heat (cosine)
open Heat.Angle (placement)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level)
open Insertion (centered)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped BigOperators

variable {β N : ℝ} {ν : Collision.State} {r R : ℕ} {p : Charge Site}

def centers (u v z : Site) : Option Bool → Site :=
  fun i => i.elim z (fun b => if b then u else v)

def triple (R r : ℕ) (u v z : Site) : Prop :=
  Inside R R (centers u v z) (fun _ => 2*r+1)

def shiftedBond (ν : Collision.State) (z : Site) (j : Fin 3) : Observable :=
  fun σ => centered ν j (moveSpin z σ)

theorem shiftedBond_eq (ν : Collision.State) (z : Site) (j : Fin 3) :
    shiftedBond ν z j = fun σ => bondValue 2 (z,j) σ - ∫ τ, bondValue 2 (0,j) τ ∂ν.toMeasure := by
  funext σ
  simp [shiftedBond,centered,bondValue_apply,target,moveSpin]

def gap (ν : Collision.State) (p : Charge Site) (z : Site) (j : Fin 3) (q : Charge Site) : ℝ :=
  readCharge ν q * outer ν p (fun σ => cosine q σ * shiftedBond ν z j σ) -
    (∫ σ, cosine q σ * shiftedBond ν z j σ ∂ν.toMeasure) * outer ν p (cosine q)

private def edge (z : Site) (j : Fin 3) := evaluation z / evaluation (target (z,j))

private theorem shift_edge (z : Site) (j : Fin 3) : shifted z (edge 0 j) = edge z j := by
  ext w : 1
  change w (z+0) / w (z+target (0,j)) = w z / w (target (z,j))
  simp [target]

private theorem local_edge (j : Fin 3) : Local (edge 0 j) (2*r+1) := by
  have h₀ : (0:Site) ∈ box 0 := mem_box_norm.mpr (by simp)
  exact ((local_spin (Cut.box_subset (by decide : 0 ≤ 1) h₀)).div
    (local_spin (Pressure.step_mem_box_succ h₀ j).1)).mono (by omega)

private theorem gap_eq (ν : Collision.State) (p : Charge Site) (z : Site) (j : Fin 3)
    (q : Charge Site) :
    gap ν p z j q = placement (readCharge ν) p (edge z j)
      (∫ τ, bondValue 2 (0,j) τ ∂ν.toMeasure) q q := by
  have he : cosine (edge z j) = bondValue 2 (z,j) := Heat.cosine_bond (z,j)
  rw [gap,outer_placement,he,read_cosine,shiftedBond_eq]

private theorem double (u v z : Site) (x : Slots Bool r) :
    charges (centers u v z ∘ some) id x = dipole (u+(x true).val) (v+(x false).val) := by
  rw [charges,Fintype.prod_bool]
  rfl

set_option maxHeartbeats 500000 in
theorem placement_bound : ∃ C > (0:ℝ),
    ∀ β ν, Row β ν → ∀ (R r : ℕ) (N : ℝ), 0 < R → 2 ≤ r →
      (2*r:ℝ) * m β ≤ 1 → 0 ≤ N →
      ∀ p, 0 < readCharge ν p → Reader β R (outer ν p) → Bounded β (outer ν p) R N →
      ∀ u v z, triple R r u v z → ∀ j : Fin 3,
        (𝔼 x : ↥(box r), 𝔼 y : ↥(box r), |gap ν p z j (dipole (u+x.val) (v+y.val))|)^2 ≤
          C * outer ν p (bondValue 2 (z,j)) * prediction β (centered ν j) (2*r+1) * N *
            (level β r ^ 2)^4 := by
  obtain ⟨A,D,hA,hD,ha⟩ := separated_bound
  refine ⟨A*D^2,by positivity,?_⟩
  intro β ν hν R r N hR hr hm hN p hp hl hb u v z hz j
  have h := ha β ν hν R r N hR hr hm hN p hp hl hb Bool (centers u v z)
    id hz (edge 0 j) (local_edge j) (∫ τ, bondValue 2 (0,j) τ ∂ν.toMeasure)
  have he : cosine (edge z j) = bondValue 2 (z,j) := Heat.cosine_bond (z,j)
  have he' : cosine (edge 0 j) = bondValue 2 (0,j) := Heat.cosine_bond (0,j)
  simp only [show centers u v z none = z from rfl,shift_edge,he,he',double,
    ← gap_eq,Fintype.card_bool] at h
  let G := fun x : Slots Bool r => |gap ν p z j (dipole (u+(x true).val) (v+(x false).val))|
  have hmean : (𝔼 x : ↥(box r), 𝔼 y : ↥(box r),
      |gap ν p z j (dipole (u+x.val) (v+y.val))|) = 𝔼 w, G w := by
    rw [expect_comm]
    exact (Panel.expect_pair (fun d : ↥(box r) × ↥(box r) =>
      |gap ν p z j (dipole (u+d.2.val) (v+d.1.val))|)).symm.trans
      (Fintype.expect_equiv (Equiv.boolArrowEquivProd _).symm _ G (fun _ => rfl))
  have hcard : (Fintype.card (Slots Bool r):ℝ) = (box r).card ^ 2 := by
    simp [Slots]
  have hpos : 0 < ((box r).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨0,mem_box_norm.mpr (by simp)⟩)
  rw [hmean,Fintype.expect_eq_sum_div_card,hcard,div_pow,div_le_iff₀ (by positivity)]
  refine h.trans_eq ?_
  unfold centered
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Mark
end
