module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Total

/-! # Infinitesimal displacement and its difference from flux translation

Differentiate the total Ward identities with the origin at the first
insertion. On the other insertion the velocity changes by a polynomial
of degree at most two. Its linear coefficient is the only correction to
the commutator of the geometric translation with the flux. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open Grading (Action Form)
open scoped Topology InnerProductSpace

namespace Ward

open Coordinate

variable {E : Type} [AddCommGroup E] [Module ℝ E]

def physical (D : Fin 3 → Module.End ℝ E) (u : Space) : Module.End ℝ E :=
  u 0 • D 0 + u 1 • D 1 + u 2 • D 2

def remainder (A : Action E) (D : Fin 3 → Module.End ℝ E) (u : Space) : Module.End ℝ E :=
  physical D u - shift A u

/-- The derivative in this convention moves the first insertion.
The second is at the origin. -/
structure Flow (A : Action E) (G : Space → Form E) (D : Fin 3 → Module.End ℝ E) : Prop
    extends Total A G where
  separate : ∀ x, (∀ z ≠ 0, ∀ y, G z x y = 0) → x = 0
  exchange : ∀ z ≠ 0, ∀ x y, G (-z) x y = G z y x
  dilate : ∀ z ≠ 0, ∀ x y, G z (A.D x + shift A z x) y + G z x (A.D y) = 0
  translate : ∀ z ≠ 0, ∀ i x y, G z (A.P i x) y = -G z x (A.P i y)
  derivative : ∀ z ≠ 0, ∀ v x y,
    HasDerivAt (fun t : ℝ => G (z+t • v) x y) (G z (physical D v x) y) 0

variable {A : Action E} {G : Space → Form E} {D : Fin 3 → Module.End ℝ E}
    {x y : E} {z : Space} {d : ℝ} {m : ℕ}

theorem physical_basis (D : Fin 3 → Module.End ℝ E) (i : Fin 3) :
    physical D (basis i) = D i := by
  fin_cases i <;> norm_num [physical,basis,PiLp.single_apply]

theorem shift_basis (A : Action E) (i : Fin 3) :
    shift A (basis i) = A.P i := physical_basis A.P i

theorem lower_basis (A : Action E) (i : Fin 3) :
    lower A (basis i) = A.K i := physical_basis A.K i

theorem remainder_basis (A : Action E) (D : Fin 3 → Module.End ℝ E) (i : Fin 3) :
    remainder A D (basis i) = D i - A.P i := by
  rw [remainder,physical_basis,shift_basis]

theorem remainder_sum (A : Action E) (D : Fin 3 → Module.End ℝ E) (u : Space) (x : E) :
    remainder A D u x = ∑ i, u i • remainder A D (basis i) x := by
  simp only [Fin.sum_univ_three,remainder_basis]
  simp only [remainder,physical,shift,
    LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_sub]
  abel

theorem shift_add (A : Action E) (u v : Space) :
    shift A (u+v) = shift A u + shift A v := by
  simp only [shift,PiLp.add_apply,add_smul]
  abel

theorem shift_sub (A : Action E) (u v : Space) :
    shift A (u-v) = shift A u - shift A v := by
  simp only [shift,PiLp.sub_apply,sub_smul]
  abel

theorem cross_add (u v w : Space) :
    axialCross (u+v) w = axialCross u w + axialCross v w := by
  simp [axialCross,WithLp.ofLp_add,map_add,WithLp.toLp_add]

theorem cross_smul (s : ℝ) (u v : Space) :
    axialCross (s • u) v = s • axialCross u v := by
  simp [axialCross,WithLp.ofLp_smul,map_smul,WithLp.toLp_smul]

namespace Flow

theorem skew (h : Flow A G D) (hz : z ≠ 0) (u : Space) (x y : E) :
    G z (shift A u x) y = -G z x (shift A u y) := by
  simp only [shift,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,
    smul_eq_mul,h.translate z hz]
  ring

theorem near (hz : z ≠ 0) (v : Space) : ∀ᶠ t : ℝ in 𝓝 0, z+t • v ≠ 0 := by
  have he : Continuous (fun t : ℝ => z+t • v) := by fun_prop
  exact (he.tendsto 0).eventually (eventually_ne_nhds (by simpa using hz))

/-- Use a quadratic expansion of the velocity in the second slot. The
constant term transfers the derivative, the linear term is a second
total flux, and the quadratic term disappears at the derivative. -/
theorem commute_of_expansion (h : Flow A G D) (i : Fin 3) (Q : Module.End ℝ E)
    (R : E → E) (B C : Space → E → E)
    (hB : ∀ z ≠ 0, ∀ x y, G z (Q x) y + G z x (B (-z) y) = 0)
    (hC : ∀ z ≠ 0, ∀ x y, G z (R x) y + G z x (C (-z) y) = 0)
    (hexp : ∀ z y, ∃ w, ∀ t : ℝ, B (-(z+t • basis i)) y =
      B (-z) y - t • C (-z) y + t^2 • w)
    (hR : ∀ x, R x = Q (A.P i x) - A.P i (Q x)) (x : E) :
    remainder A D (basis i) (Q x) = Q (remainder A D (basis i) x) := by
  apply sub_eq_zero.mp
  apply h.separate
  intro z hz y
  obtain ⟨w,hw⟩ := hexp z y
  have ht := hasDerivAt_id' (0 : ℝ)
  have hd (a b : E) := h.derivative z hz (basis i) a b
  have he := (hd (Q x) y).add (((hd x (B (-z) y)).sub
    (ht.mul (hd x (C (-z) y)))).add ((ht.pow 2).mul (hd x w)))
  have he' := he.congr_of_eventuallyEq (f₁ := fun _ : ℝ => (0:ℝ)) (by
    filter_upwards [near hz (basis i)] with t ht'
    have hs := hB _ ht' x y
    rw [hw,map_add,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hs
    exact hs.symm)
  have h₁ := he'.unique (hasDerivAt_const (0:ℝ) (0:ℝ))
  norm_num [physical_basis] at h₁
  have h₂ := hB z hz (D i x) y
  have h₃ := hC z hz x y
  rw [hR,map_sub,LinearMap.sub_apply] at h₃
  simp only [remainder_basis,LinearMap.sub_apply,map_sub]
  linarith only [h₁,h₂,h₃]

theorem commuteD_basis (h : Flow A G D) (ha : A.Law) (i : Fin 3) (x : E) :
    remainder A D (basis i) (A.D x) = A.D (remainder A D (basis i) x) := by
  refine h.commute_of_expansion i A.D (A.P i) (fun z y => A.D y + shift A z y)
    (fun _ y => A.P i y) ?_ ?_ ?_ ?_ x
  · intro z hz x y
    have he := h.dilate _ (neg_ne_zero.mpr hz) y x
    rw [h.exchange _ hz,h.exchange _ hz,add_comm] at he
    exact he
  · intro z hz x y
    rw [h.translate _ hz,neg_add_cancel]
  · intro z y
    refine ⟨0,fun t => ?_⟩
    rw [show -(z+t • basis i) = -z - t • basis i by abel,shift_sub,shift_smul,shift_basis,
      LinearMap.sub_apply,LinearMap.smul_apply,smul_zero,add_zero,add_sub_assoc]
  intro a
  rw [ha.dp,add_sub_cancel_left]

private theorem rotate_shift (ha : A.Law) (i j : Fin 3) (x : E) :
    shift A (axialCross (basis i) (basis j)) x =
      A.T j (A.P i x) - A.P i (A.T j x) := by
  have he : (A.T j (A.P i x)) = A.P i (A.T j x) +
      (if (j+2) = i then A.P (j+1) x else 0) -
      (if (j+1) = i then A.P (j+2) x else 0) := by
    have hj : A.T j = A.M (j+1) (j+2) := by fin_cases j <;> rfl
    rw [hj,ha.mp]
  rw [he]
  fin_cases i <;> fin_cases j <;>
    norm_num [shift,axialCross,cross_apply,basis,PiLp.single_apply,Fin.reduceAdd]

theorem commuteT_basis (h : Flow A G D) (ha : A.Law) (i j : Fin 3) (x : E) :
    remainder A D (basis i) (A.T j x) = A.T j (remainder A D (basis i) x) := by
  let v := axialCross (basis i) (basis j)
  refine h.commute_of_expansion i (A.T j) (shift A v) (fun z y => spinAt A z (basis j) y)
    (fun _ y => shift A v y) ?_ ?_ ?_ (rotate_shift ha i j) x
  · intro z hz a b
    have he := h.rotation _ (neg_ne_zero.mpr hz) (basis j) b a
    rw [h.exchange _ hz,h.exchange _ hz,along_basis,add_comm] at he
    exact he
  · intro z hz a b
    rw [h.skew hz,neg_add_cancel]
  intro z y
  refine ⟨0,fun t => ?_⟩
  rw [spinAt,spinAt,show -(z+t • basis i) = -z + (-t) • basis i by module,
    cross_add,cross_smul,shift_add,shift_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_zero,add_zero]
  unfold v
  module

end Flow
end Ward

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
