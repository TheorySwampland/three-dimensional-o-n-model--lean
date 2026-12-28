module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Energy.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Pair.Floor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Direction

/-! Two-component magnetic states on a sphere. The normalization fixes
both Cartesian vacuum pairings at one and leaves distinct labels orthogonal. -/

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

def leg (K : Kernel 2) (Δ t : ℝ) (x : Point 2) (i j : Fin 2) : Magnetic K Δ :=
  (2*t)^(2*Δ) • state (magneticExtension K) Δ ![i,j] ![t • x,-(t • x)]

theorem leg_mem (K : Kernel 2) (Δ : ℝ) (ht : 0 < t) (ht' : t < 1)
    (hx : radius x = 1) (i j : Fin 2) : leg K Δ t x i j ∈ Pair.space K Δ :=
  (Pair.space K Δ).smul_mem _ (Pair.point K Δ (Or.inr rfl) _ (antipodal hx ht ht'))

variable (h : Dose.Leg.Geometry K Δ) (ht : 0 < t) (ht' : t < 1)
include h ht ht'

theorem leg_inner (hx : radius x = 1) (i j : Fin 2) :
    ⟪vacuum K Δ,leg K Δ t x i j⟫_ℝ = if i = j then 1 else 0 := by
  rw [leg,real_inner_smul_right,Pair.inside h _ (antipodal hx ht ht')]
  simp only [Pair.edge,Collision.powerKernel,Matrix.cons_val_zero,Matrix.cons_val_one,
    interaction_radius,radius_antipodal,radius_smul ht.le,hx,mul_one]
  split
  · rw [neg_mul,Real.rpow_neg (by positivity),
      mul_inv_cancel₀ (Real.rpow_pos_of_pos (by positivity) _).ne']
  rw [mul_zero]

theorem leg_frame {Q : Tensor} (hQ : Q.transpose * Q = 1)
    (hx : radius x = 1) (i j : Fin 2) :
    Radial.spatial (magneticExtension K) Δ Q (leg K Δ t x i j) = leg K Δ t (Q.mulVec x) i j := by
  have he : Q.mulVec ∘ (![t • x,-(t • x)] : Config 2 2) =
      ![t • Q.mulVec x,-(t • Q.mulVec x)] := by
    funext k
    fin_cases k <;> simp [Matrix.mulVec_smul,Matrix.mulVec_neg]
  rw [leg,leg,map_smul,spatial_state h.conformal hQ _ (antipodal hx ht ht'),he]

theorem leg_flow (hu : UnitRadius s) (hx : radius x = 1) (i j : Fin 2) :
    flow (magneticExtension K) Δ s (leg K Δ t x i j) = leg K Δ (s*t) x i j := by
  have he : s • (![t • x,-(t • x)] : Config 2 2) =
      ![(s*t) • x,-((s*t) • x)] := by
    funext k
    fin_cases k <;> simp [smul_smul]
  rw [leg,leg,map_smul,flow_state h.conformal h.bounded hu _ (antipodal hx ht ht'),he,
    energy_eq _ _ hu.1,show ((Nat.succ 1):ℝ) = 2 by norm_num,smul_smul,← Real.mul_rpow (by positivity) hu.1.le,
    show 2*t*s = 2*(s*t) by ring]

omit ht ht' in
theorem kernel_conformal : Conformal K Δ := by
  have he : spin (magneticExtension K) = K := funext fun m => funext (magneticExtension_spin K m)
  exact he ▸ conformal_spin h.conformal

omit ht ht' in
theorem kernel_reindex (l : Fin 4 → Fin 2) {w : Config 2 4} (hw : Function.Injective w) :
    K 4 (l ∘ order) (w ∘ order) = K 4 l w := by
  have he : spin (magneticExtension K) = K := funext fun m => funext (magneticExtension_spin K m)
  exact he ▸ reindex h.conformal l hw order

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel
end
