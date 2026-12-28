module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel.Ground
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Flip

/-! An even family in a band below three has constant angular projection.
Only the scalar and first Legendre polynomials can occur, and reversal
excludes the latter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel

open Critical
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Foundation Filter MeasureTheory Stress Stress.Geometry
open Stress.Insertion Stress.Insertion.Radial
open Dose.Leg (Magnetic)
open Dose.Neutral.Dipole (unitAxis axis_unit point_unit position position_radius
  antipodal vacuum order doublet shot)
open Crossing.Mobius (frame point point_injective Interior)
open Trigonometric (Equivariant)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t s e : ℝ} {x : Point 2} {z : ℂ} {P : FieldLaw 2}
    {S : LatticeFamily}

open Matrix Polynomial
open Dose.Neutral.Dipole (align move_shot)

private theorem leg_zero (s : ℝ) : Polar.leg 0 s = 1 := by
  simp [Polar.leg,shiftedLegendre]

private theorem leg_neg : Polar.leg 1 (-1) = -1 := by
  rw [Polar.leg,shiftedLegendre_eval_symm]
  norm_num [← coeff_zero_eq_aeval_zero',coeff_shiftedLegendre]

theorem scalar {F : Point 2 → Magnetic K Δ} {n : ℕ} {c : ℕ → ℝ}
    (hn : n < 2) (h : Polar.Expansion F F (Finset.range (n+1)) c)
    (hr : F (-unitAxis) = F unitAxis) (hx : radius x = 1) :
    F x = F unitAxis := by
  have hmul : ∀ v w, radius v = 1 → radius w = 1 → ⟪F v,F w⟫_ℝ = c 0 := by
    intro v w hv hw
    rw [h _ _ hv hw]
    interval_cases n
    · simp [leg_zero]
    have he := h unitAxis (-unitAxis) axis_unit ((radius_neg _).trans axis_unit)
    have hf := h unitAxis unitAxis axis_unit axis_unit
    have hd : unitAxis ⬝ᵥ unitAxis = 1 := by rw [← radius_sq,axis_unit,one_pow]
    rw [hr,hf] at he
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,dotProduct_neg,hd,
      Polar.leg_one,leg_neg,leg_zero,mul_one,mul_neg_one] at he
    have hz : c 1 = 0 := by linarith only [he]
    simp [Finset.sum_range_succ,leg_zero,hz]
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_left,inner_sub_right,inner_sub_right,hmul _ _ hx hx,hmul _ _ hx axis_unit,
    hmul _ _ axis_unit hx,hmul _ _ axis_unit axis_unit,sub_self]

variable (h : Dose.Leg.Geometry K Δ) (ht : 0 < t) (hu : t < 1)
include h ht hu

theorem reverse : shot K Δ t (-unitAxis) = shot K Δ t unitAxis := by
  let U := planeFrame (Dose.Leg.pair 1).1 (Dose.Leg.pair 1).2 (-Real.pi)
  have hU : U.transpose * U = 1 := plane_orthogonal (Dose.Leg.pair_lt 1).ne _
  have hm : U.mulVec unitAxis = -unitAxis := by
    rw [show U.mulVec unitAxis = Dose.Leg.half 1 unitAxis from plane_mulVec _ _ _ _]
    ext k
    fin_cases k <;> simp [Dose.Leg.half_apply,unitAxis,axis]
  have hr := move_shot h hU axis_unit ht hu
  rw [hm] at hr
  rw [← hr,Dose.Neutral.Dipole.shot_axis ht hu]
  have hv : Radial.spatial (magneticExtension K) Δ U (vacuum K Δ) = vacuum K Δ :=
    Dose.Neutral.Dipole.move_vacuum h hU
  rw [Dose.Neutral.Dipole.centered,map_sub,hv,Dose.Neutral.Dipole.shell,map_smul,map_sum]
  change _ • ∑ j, Dose.Leg.flip K Δ 1 _ - _ = _
  simp only [Dose.Neutral.Dipole.fixed_doublet h]

theorem projection_angle (hv : Pair.UnitVacuum K Δ) (hW : Spin.Sector (Pair.centered K Δ))
    (he : 1 ≤ e) (he' : e < 3) (hx : radius x = 1) :
    Energy.cut h.conformal h.bounded e (shot K Δ t x) =
      Energy.cut h.conformal h.bounded e (shot K Δ t unitAxis) := by
  let F := fun u => Energy.cut h.conformal h.bounded e (shot K Δ t u)
  have hf : Equivariant F := by
    intro Q hQ u hu'
    unfold F
    rw [← Energy.cut_frame h.conformal h.bounded e hQ,move_shot h hQ hu' ht hu]
  have hm (v : Point 2) (hv' : radius v = 1) : F v ∈ Pair.centered K Δ := by
    unfold F
    rw [shot_eq _ _ ht hv']
    exact Energy.cut_invariant h.conformal h.bounded e (Pair.centered_closed K Δ)
      (fun _ hr _ => Pair.flow_centered h hr) (vector_centered h ht hu hv hv' .singlet)
  obtain ⟨c,hh,_⟩ := hf.expansion h.conformal h.bounded hW (Pair.centered_closed K Δ)
    hm he (Energy.cut_mem _ _ e _)
  have hn : ⌊e-1⌋₊ < 2 := Nat.floor_lt (by linarith only [he]) |>.mpr (by norm_num; linarith)
  exact scalar hn hh (by unfold F; rw [reverse h ht hu]) hx

theorem project_unit (hv : Pair.UnitVacuum K Δ) (hW : Spin.Sector (Pair.centered K Δ))
    (he : 1 ≤ e) (he' : e < 3) (hf : Floor K Δ e) (hx : radius x = 1) :
    Energy.cut h.conformal h.bounded e (shot K Δ t x) = t^e • ground h e := by
  rw [projection_angle h ht hu hv hW he he' hx,project h (one_pos.trans_le he) hf ht hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel
end
