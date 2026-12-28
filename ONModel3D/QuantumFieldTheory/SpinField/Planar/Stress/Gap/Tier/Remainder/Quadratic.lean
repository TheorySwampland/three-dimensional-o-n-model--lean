module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Real

/-! # The special conformal velocity under a change of center

The linear term is the sum of a dilation and a rotation with their
induced translations. Its total flux transfers it to the other slot.
The resulting bracket with a geometric translation is exactly the
bracket with the corresponding flux translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open Grading (Action Form)
open scoped Topology InnerProductSpace

namespace Ward

open Coordinate
open scoped Matrix

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {A : Action E} {G : Space → Form E} {D : Fin 3 → Module.End ℝ E}
    {x y : E} {z : Space} {d : ℝ} {m : ℕ}

private theorem cross_triple (z v b : Space) :
    axialCross z (axialCross v b) = ⟪z,b⟫_ℝ • v - ⟪z,v⟫_ℝ • b := by
  have h₁ : z.ofLp ⬝ᵥ b.ofLp = ⟪z,b⟫_ℝ := by
    rw [real_inner_comm]
    simp [EuclideanSpace.inner_eq_star_dotProduct]
  have h₂ : v.ofLp ⬝ᵥ z.ofLp = ⟪z,v⟫_ℝ := by
    simp [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [axialCross,WithLp.ofLp_toLp,cross_cross_eq_smul_sub_smul',h₁,h₂,
    WithLp.toLp_sub,WithLp.toLp_smul,WithLp.toLp_ofLp]

def quadratic (z b : Space) : Space := (2*⟪z,b⟫_ℝ) • z - ‖z‖^2 • b

theorem quadratic_add (z v b : Space) (t : ℝ) :
    quadratic (z+t • v) b = quadratic z b +
      t • ((2*⟪v,b⟫_ℝ) • z + (2:ℝ) • axialCross z (axialCross v b)) +
      t^2 • quadratic v b := by
  unfold quadratic
  rw [inner_add_left,real_inner_smul_left,norm_add_sq_real,real_inner_smul_right,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,cross_triple]
  module

def linearAt (A : Action E) (z v b : Space) (x : E) :=
  (2*⟪v,b⟫_ℝ) • (A.D x + shift A z x) + (2:ℝ) • spinAt A z (axialCross v b) x

def linearPart (A : Action E) (v b : Space) (x : E) :=
  (2*⟪v,b⟫_ℝ) • A.D x + (2:ℝ) • along A (axialCross v b) x

theorem lowerAt_add (A : Action E) (z v b : Space) (t : ℝ) (x : E) :
    lowerAt A (z+t • v) b x = lowerAt A z b x + t • linearAt A z v b x +
      t^2 • shift A (quadratic v b) x := by
  change lower A b x + (2*⟪z+t • v,b⟫_ℝ) • A.D x +
    (2:ℝ) • along A (axialCross (z+t • v) b) x + shift A (quadratic (z+t • v) b) x = _
  rw [quadratic_add,inner_add_left,real_inner_smul_left,cross_add,cross_smul,
    along_add,along_smul]
  simp only [shift_add,shift_smul,LinearMap.add_apply,LinearMap.smul_apply]
  unfold quadratic linearAt spinAt lowerAt
  module

theorem linearPart_kp (ha : A.Law) (i j : Fin 3) (x : E) :
    linearPart A (basis i) (basis j) x = A.K j (A.P i x) - A.P i (A.K j x) := by
  have he := Coordinate.bracket ha (basis i) (basis j) x
  rw [along_basis,along_basis,ha.bracket,neg_inj] at he
  rw [linearPart,basis_inner,← he,ha.kp,A.M_swap j i,LinearMap.neg_apply]
  by_cases h : i = j
  · rw [ite_eq_left h,ite_eq_left h.symm]
    module
  rw [ite_eq_right h,ite_eq_right (Ne.symm h)]
  module

namespace Flow

theorem linear_flux (h : Flow A G D) (hz : z ≠ 0) (v b : Space) (x y : E) :
    G z (linearPart A v b x) y + G z x (linearAt A (-z) v b y) = 0 := by
  have hd := h.dilate _ (neg_ne_zero.mpr hz) y x
  have hr := h.rotation _ (neg_ne_zero.mpr hz) (axialCross v b) y x
  rw [h.exchange _ hz,h.exchange _ hz] at hd hr
  simp only [linearPart,linearAt,map_add,map_smul,LinearMap.add_apply,
    LinearMap.smul_apply,smul_eq_mul]
  rw [map_add] at hd
  linear_combination (2*⟪v,b⟫_ℝ) * hd + 2 * hr

theorem commuteK_basis (h : Flow A G D) (ha : A.Law) (i j : Fin 3) (x : E) :
    remainder A D (basis i) (A.K j x) = A.K j (remainder A D (basis i) x) := by
  refine h.commute_of_expansion i (A.K j) (linearPart A (basis i) (basis j))
    (fun z y => lowerAt A z (basis j) y)
    (fun z y => linearAt A z (basis i) (basis j) y) ?_
    (fun _ hz => h.linear_flux hz _ _) ?_ (linearPart_kp ha i j) x
  · intro z hz a b
    have he := h.special _ (neg_ne_zero.mpr hz) (basis j) b a
    rw [h.exchange _ hz,h.exchange _ hz,lower_basis,add_comm] at he
    exact he
  intro z y
  refine ⟨shift A (quadratic (basis i) (basis j)) y,fun t => ?_⟩
  rw [show -(z+t • basis i) = -z+(-t) • basis i by module,
    lowerAt_add,neg_sq,neg_smul,sub_eq_add_neg]

theorem commuteD (h : Flow A G D) (ha : A.Law) (v : Space) (x : E) :
    remainder A D v (A.D x) = A.D (remainder A D v x) := by
  simp only [remainder_sum A D v,map_sum,map_smul,h.commuteD_basis ha]

theorem commuteT (h : Flow A G D) (ha : A.Law) (v : Space) (i : Fin 3) (x : E) :
    remainder A D v (A.T i x) = A.T i (remainder A D v x) := by
  simp only [remainder_sum A D v,map_sum,map_smul,h.commuteT_basis ha]

theorem commuteK (h : Flow A G D) (ha : A.Law) (v : Space) (i : Fin 3) (x : E) :
    remainder A D v (A.K i x) = A.K i (remainder A D v x) := by
  simp only [remainder_sum A D v,map_sum,map_smul,h.commuteK_basis ha]

theorem stable (h : Flow A G D) (ha : A.Law) (v : Space)
    (hx : x ∈ isotype A m d) : remainder A D v x ∈ isotype A m d := by
  obtain ⟨hp,hs⟩ := mem_isotype.mp hx
  refine ⟨⟨?_,fun i => ?_⟩,?_⟩
  · rw [← h.commuteD ha,hp.eigen,map_smul]
  · rw [← h.commuteK ha,hp.kill,map_zero]
  unfold Grading.Action.Spin at *
  have he := congrArg (remainder A D v) hs
  simp only [Grading.Action.casimir,map_neg,map_sum,h.commuteT ha,map_smul] at he
  exact he

theorem physical_shift (h : Flow A G D) (v : Space) (i : Fin 3) (x : E) :
    physical D v (A.P i x) = A.P i (physical D v x) := by
  apply sub_eq_zero.mp
  apply h.separate
  intro z hz y
  have hd := (h.derivative z hz v x (A.P i y)).neg
  have he := (h.derivative z hz v (A.P i x) y).unique
    (hd.congr_of_eventuallyEq ((near hz v).mono fun _ hw => h.translate _ hw i x y))
  rw [map_sub,LinearMap.sub_apply,h.translate _ hz,he,sub_self]

theorem commuteP {B : Form E} (h : Flow A G D) (ha : A.Law) (hb : A.Radial B)
    (v : Space) (i : Fin 3) (x : E) :
    remainder A D v (A.P i x) = A.P i (remainder A D v x) := by
  have hp (j : Fin 3) : A.P j (A.P i x) = A.P i (A.P j x) := by
    apply sub_eq_zero.mp
    apply hb.toPositive.zero
    have he (y : E) : B (A.P j (A.P i x) - A.P i (A.P j x)) y = 0 := by
      rw [map_sub,LinearMap.sub_apply,hb.adj,hb.adj,hb.adj,hb.adj,ha.kk i j,sub_self]
    exact he _
  simp only [remainder,LinearMap.sub_apply,map_sub,h.physical_shift,shift,
    LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,hp]

end Flow
end Ward

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
