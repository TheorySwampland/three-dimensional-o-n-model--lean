module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Link
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Plane

/-! # The heat step and plane adjoint from the two-point Ward identities

At the reflected insertion, the quadratic velocity along the normal
has a dilation component and a positive translation component. The
tangential velocity instead contributes a rotation and a negative
translation. The physical derivative is symmetric by differentiating
the symmetric plane form. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open Grading (Action Form)
open scoped Topology InnerProductSpace

namespace Ward

open Coordinate

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {A : Action E} {G : Space → Form E} {D : Fin 3 → Module.End ℝ E}
    {J : Module.End ℝ E} {i : Fin 3} {r : ℝ}

/-- The two polar-vector actions at the actual third mirror. -/
structure Vertical (A : Action E) (J : Module.End ℝ E) : Prop where
  upper : ∀ x, J (A.P 2 x) = -A.P 2 (J x)
  lower : ∀ x, J (A.K 2 x) = -A.K 2 (J x)
  tangentP : ∀ i, i ≠ 2 → ∀ x, J (A.P i x) = A.P i (J x)
  tangentK : ∀ i, i ≠ 2 → ∀ x, J (A.K i x) = A.K i (J x)

theorem Vertical.of_motion
    (hp : ∀ u x, J (shift A u x) = -shift A (turn (basis 2) u) (J x))
    (hk : ∀ u x, J (Ward.lower A u x) = -Ward.lower A (turn (basis 2) u) (J x)) :
    Vertical A J := by
  have hn : turn (basis 2) (basis 2) = basis 2 := by
    rw [turn_formula (basis_unit 2),basis_inner,ite_eq_left rfl,one_smul]
    abel
  have ht (i : Fin 3) (hi : i ≠ 2) : turn (basis 2) (basis i) = -basis i := by
    rw [turn_formula (basis_unit 2),basis_inner,ite_eq_right (Ne.symm hi),
      zero_smul,add_zero,zero_sub]
  constructor
  · intro x
    simpa only [hn,shift_basis] using hp (basis 2) x
  · intro x
    simpa only [hn,lower_basis] using hk (basis 2) x
  · intro i hi x
    have he := hp (basis i) x
    rw [shift_basis,ht i hi,← neg_one_smul ℝ (basis i),shift_smul,shift_basis,
      LinearMap.smul_apply,neg_one_smul,neg_neg] at he
    exact he
  intro i hi x
  have he := hk (basis i) x
  have hs : Ward.lower A (-basis i) = -A.K i :=
    (physical_neg A.K _).trans (congrArg Neg.neg (lower_basis A _))
  rw [lower_basis,ht i hi,hs,LinearMap.neg_apply,neg_neg] at he
  exact he

theorem Vertical.scale (h : Vertical A J) (ha : A.Law) (x : E) :
    J (A.D x) = A.D (J x) := by
  have he := congrArg J (ha.kp 2 2 x)
  simp only [ite_true,A.M_diag,LinearMap.zero_apply,smul_zero,sub_zero,map_add,
    map_smul,h.lower,h.upper,map_neg,neg_neg] at he
  rw [ha.kp] at he
  simp only [ite_true,A.M_diag,LinearMap.zero_apply,smul_zero,sub_zero] at he
  linear_combination (norm := module) (-1/2:ℝ) • he

theorem Vertical.turns (h : Vertical A J) (ha : A.Law) (hi : i ≠ 2) (x : E) :
    J (A.M 2 i x) = -A.M 2 i (J x) := by
  have he := congrArg J (ha.kp 2 i x)
  simp only [ite_eq_right (Ne.symm hi),add_zero,map_sub,map_smul,h.lower,
    h.tangentP i hi,map_neg] at he
  rw [ha.kp,ite_eq_right (Ne.symm hi),add_zero] at he
  linear_combination (norm := module) (1/2:ℝ) • he

private theorem lower_vertical (A : Action E) (r : ℝ) (y : E) :
    lowerAt A (-(r • basis 2)) (basis 2) y =
      A.K 2 y - (2*r) • A.D y + r^2 • A.P 2 y := by
  have h₀ : axialCross (basis 2) (basis 2) = 0 := by simp [axialCross]
  have h₁ : along A 0 = 0 := by simp [along]
  rw [lowerAt,lower_basis,← neg_smul,real_inner_smul_left,basis_inner,
    ite_eq_left rfl,mul_one,cross_smul,h₀,smul_zero,h₁,LinearMap.zero_apply,smul_zero,
    add_zero,norm_smul,basis_unit,mul_one,Real.norm_eq_abs,sq_abs,neg_sq]
  rw [show (2*(-r)) • ((-r) • basis 2) - r^2 • basis 2 = r^2 • basis 2 by module,
    shift_smul,shift_basis,LinearMap.smul_apply]
  module

private theorem lower_tangent (ha : A.Law) (hi : i ≠ 2) (y : E) :
    lowerAt A (-(basis 2)) (basis i) y =
      A.K i y - (2:ℝ) • A.M 2 i y - A.P i y := by
  have he := Coordinate.bracket ha (basis 2) (basis i) y
  rw [along_basis,along_basis,ha.bracket,neg_inj] at he
  rw [lowerAt,lower_basis,inner_neg_left,basis_inner,ite_eq_right (Ne.symm hi),
    neg_zero,mul_zero,zero_smul,add_zero,norm_neg,basis_unit,one_pow,one_smul,
    zero_smul,zero_sub,← neg_one_smul ℝ (basis i),shift_smul,shift_basis,
    LinearMap.smul_apply,← neg_one_smul ℝ (basis 2),cross_smul,along_smul,
    LinearMap.smul_apply,← he]
  module

namespace Flow

private theorem adjoint (h : Flow A G D) {z : Space} (hz : z ≠ 0)
    (i : Fin 3) (x y : E) :
    G z (A.K i x) y = G z x (-(lowerAt A (-z) (basis i) y)) := by
  have he := h.special _ (neg_ne_zero.mpr hz) (basis i) y x
  rw [h.exchange _ hz,h.exchange _ hz,lower_basis,add_comm] at he
  rw [map_neg]
  exact eq_neg_of_add_eq_zero_left he

private theorem normal_adjoint (h : Flow A G D) (ha : A.Law) (hv : Vertical A J)
    (hr : 0 < r) (x y : E) :
    G (r • basis 2) (A.K 2 x) (J y) =
      G (r • basis 2) x (J (A.K 2 y + (2*r) • A.D y + r^2 • A.P 2 y)) := by
  have hz : r • basis 2 ≠ 0 :=
    smul_ne_zero hr.ne' (norm_ne_zero_iff.mp ((basis_unit 2).trans_ne one_ne_zero))
  rw [h.adjoint hz,lower_vertical,map_add J,map_add J,hv.lower,map_smul,
    hv.scale ha,map_smul,hv.upper]
  congr 1
  module

private theorem tangent_adjoint (h : Flow A G D) (ha : A.Law) (hv : Vertical A J)
    (hi : i ≠ 2) (x y : E) :
    G (basis 2) (A.K i x) (J y) =
      G (basis 2) x (J (A.P i y - (2:ℝ) • A.M 2 i y - A.K i y)) := by
  have hz := norm_ne_zero_iff.mp ((basis_unit 2).trans_ne one_ne_zero)
  rw [h.adjoint hz,lower_tangent ha hi,map_sub J,map_sub J,hv.tangentP i hi,
    hv.tangentK i hi,map_smul,hv.turns ha hi]
  congr 1
  module

open Critical NonGaussian QFTInfra.Foundation
open Critical.Interaction hiding radius

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ω : Spacing → Spacing}
    {n : ℕ → ℕ} {P : Tower.System ν ω n E}

section Pair

variable (R : Tower.Readings P) (S : Tower.Symmetry P)
    {B : Action P.carrier} {δ : Fin 3 → Module.End ℝ P.carrier}
    (h : Flow B R.G δ)

private theorem read_plane (hr : 0 < r) (x y : P.carrier) :
    P.quotient.plane r x y = R.G (r • basis 2) x (S.J (basis 2) y) := by
  rw [R.plane S 2 hr,S.orient_last,S.orient_last]

include h in
private theorem read_shift (hv : Vertical B (S.J (basis 2))) (hr : 0 < r)
    (x y : P.carrier) : P.quotient.plane r (B.P 2 x) y = P.quotient.plane r x (B.P 2 y) := by
  have hz : r • basis 2 ≠ 0 :=
    smul_ne_zero hr.ne' (norm_ne_zero_iff.mp ((basis_unit 2).trans_ne one_ne_zero))
  rw [read_plane R S hr,read_plane R S hr,h.translate _ hz,hv.upper,map_neg]

include h in
private theorem read_normal (ha : B.Law) (hv : Vertical B (S.J (basis 2)))
    (hr : 0 < r) (x y : P.carrier) :
    P.quotient.plane r (B.K 2 x) y =
      P.quotient.plane r x (B.K 2 y + (2*r) • B.D y + r^2 • B.P 2 y) := by
  rw [read_plane R S hr,read_plane R S hr]
  exact h.normal_adjoint ha hv hr x y

include h S in
private theorem read_derivative (hr : 0 < r) (x y : P.carrier) :
    HasDerivAt (fun t => P.quotient.plane t x y) (P.quotient.plane r (δ 2 x) y) r := by
  have hz : r • basis 2 ≠ 0 :=
    smul_ne_zero hr.ne' (norm_ne_zero_iff.mp ((basis_unit 2).trans_ne one_ne_zero))
  have hv : HasDerivAt (fun t : ℝ => t • basis 2) (basis 2) r := by
    simpa only [one_smul] using (hasDerivAt_id' r).smul_const (basis 2)
  have hd := (R.analytic x (S.J (basis 2) y) hz).differentiableAt
  have he := hd.hasFDerivAt.comp_hasDerivAt r hv
  rw [h.differential hz hd,shift_basis,remainder_basis,LinearMap.sub_apply,add_sub_cancel] at he
  rw [read_plane R S hr]
  exact he.congr_of_eventuallyEq ((lt_mem_nhds hr).mono fun t ht => read_plane R S ht x y)

include h in
theorem heat (ha : B.Law) (hv : Vertical B (S.J (basis 2))) :
    B.Heat P.quotient.plane (δ 2 - B.P 2) where
  positive := P.quotient_positive R.twist R.growing
  normal _ hr := h.read_normal R S ha hv hr
  translate _ hr := h.read_shift R S hv hr
  residual r hr x y := by
    have he := (h.read_derivative R S hr x y).unique
      ((h.read_derivative R S hr y x).congr_of_eventuallyEq
        (.of_forall fun t => P.quotient.plane_symm t x y))
    simp only [LinearMap.sub_apply,map_sub]
    rw [he,P.quotient.plane_symm r (δ 2 y) x,h.read_shift R S hv hr]
  commuteD x := by simpa only [remainder_basis] using (h.commuteD_basis ha 2 x).symm
  commuteK i x := by simpa only [remainder_basis] using (h.commuteK_basis ha 2 i x).symm
  derivative r hr x y := by
    rw [LinearMap.sub_apply,add_sub_cancel]
    exact h.read_derivative R S hr x y
  monotone x _ hu _ _ he := P.quotient.plane_anti hu he x

include h in
theorem plane (ha : B.Law) (hv : Vertical B (S.J (basis 2))) :
    B.Plane (P.quotient.plane 1) where
  toPositive := P.quotient_positive R.twist R.growing 1 one_pos
  normal x y := by
    rw [h.read_normal R S ha hv one_pos,mul_one,one_pow,one_smul]
    congr 1
    abel
  tangent i hi x y := by
    rw [read_plane R S one_pos,read_plane R S one_pos,one_smul]
    exact h.tangent_adjoint ha hv hi x y

end Pair
end Flow
end Ward

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
