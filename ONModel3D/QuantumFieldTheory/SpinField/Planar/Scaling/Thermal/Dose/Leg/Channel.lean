module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Degree

/-! The normalized one-step radial map produces a physical
single-direction channel. All its entries are true radial products,
including the reserved step at the preparation radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg

open Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial hiding step
open Neutral.Angular (step)
open scoped Topology InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ p : ℝ} {v : Space G Δ} {E : Type}
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (he : Eigen G Δ p v) (hp : 0 ≤ p) (hv : ⟪v,v⟫_ℝ = 1)
    (valid : Option E → Prop) (y : Option E → Space G Δ)
    (hy : ∀ a, y a ∈ sector p v)

def channel : Neutral.Channel valid where
  H := sector p v
  heat := heat hc hb he
  positive := by
    intro x
    change 0 ≤ ⟪x.val,normalized G Δ p (step 1) x.val⟫_ℝ
    rw [normalized,smul_apply,real_inner_smul_right]
    exact mul_nonneg (inv_pos.mpr (Real.rpow_pos_of_pos (step_unit 1).1 p)).le
      (flow_nonneg hc hb (step_unit _) _)
  symmetric := fun x z => norm_symm hc hb (step_unit 1) x.val z.val
  bounded := fun x => contract hc hb he hp hv (step_unit 1) x.property
  state := fun a => ⟨_,hy a⟩
  first := ⟨_,sector_self hv⟩
  transverse := ∅
  level := by
    intro x hx
    refine ⟨⟪x.val,v⟫_ℝ,?_⟩
    have hz : x - ⟪x.val,v⟫_ℝ • (⟨v,sector_self hv⟩ : sector p v) = 0 :=
      sub_eq_zero.mpr (Subtype.ext (fixed hc hb he hp hx))
    rw [hz]
    exact Submodule.zero_mem _
  orthogonal := fun _ _ _ h => h.elim

theorem channel_gram (k : ℕ) (a b : Option E) :
    (channel hc hb he hp hv valid y hy).gram k a b =
      (step (k-1)^p)⁻¹ * ⟪y a,flow G Δ (step (k-1)) (y b)⟫_ℝ := by
  change ⟪y a,((heat hc hb he ^ (k-1)) (⟨y b,hy b⟩ : sector p v)).val⟫_ℝ = _
  rw [iterate hc hb he,normalized,smul_apply,real_inner_smul_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg
end
