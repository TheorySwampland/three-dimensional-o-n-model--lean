module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Trace.Exponential

/-! The two orientations of one planar bond can be inserted in
succession. Their rates add to the hyperbolic cosine. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trace

open MeasureTheory PhaseDiagram LeeYang
open Large.Spectrum (Mirror)
open scoped ComplexConjugate

open QuantumFieldTheory.SpinField.Critical.Charge
open Large (prismMap uniform)
open Large.Plane (tablePartition charge coupling visibleExchange place radius shifted tableWeight)

variable {N : ℕ+} {T : Type} {i j : Fin N}

def bond (i j : Fin N) (a : ℝ) (s r : Spin N) : ℂ :=
  ((Real.exp (-a) / 2 : ℝ) : ℂ) * (coord i j s * conj (coord i j r)) +
    ((Real.exp a / 2 : ℝ) : ℂ) * (conj (coord i j s) * coord i j r)

theorem continuous_bond (i j : Fin N) (a : ℝ) (x y : T) :
    Continuous fun σ : T → Spin N => bond i j a (σ x) (σ y) := by
  have hx : Continuous fun σ : T → Spin N => coord i j (σ x) :=
    (continuous_coord i j).comp (continuous_apply x)
  have hy : Continuous fun σ : T → Spin N => coord i j (σ y) :=
    (continuous_coord i j).comp (continuous_apply y)
  exact (continuous_const.mul (hx.mul (Complex.continuous_conj.comp hy))).add
    (continuous_const.mul ((Complex.continuous_conj.comp hx).mul hy))

theorem bond_place {E : Type} (hij : i ≠ j) (a : ℝ) (u v : E → T) (e : E)
    (σ : T → Spin N) (z : T → Circle) :
    bond i j a (place hij σ z (u e)) (place hij σ z (v e)) =
      ((radius i j (σ (u e)) * radius i j (σ (v e)) : ℝ) : ℂ) *
        shifted (charge u v (.inl e)) a z := by
  rw [Large.Plane.shifted_eq, Large.Plane.charge_edge, div_eq_mul_inv (z _),
    Circle.coe_mul, Circle.coe_inv_eq_conj]
  simp only [bond, radius, place, coord_joinSpin, map_mul, Complex.conj_ofReal,
    starRingEnd_self_apply]
  push_cast
  ring

theorem norm_coord_le (hij : i ≠ j) (s : Spin N) : ‖coord i j s‖ ≤ 1 := by
  have h := norm_coord_sq hij s
  nlinarith only [h, sq_nonneg ‖(spinProj i j s).val‖]

variable [Fintype T] {x y : T} {W : (T → Spin N) → ℂ} {B q : ℝ}

theorem Inserts.tilt_bond (h : Inserts x y W B) (hW : Continuous W)
    (hij : i ≠ j) (a : ℝ) (hq : 0 ≤ q) :
    Inserts x y (fun σ => Complex.exp ((q : ℂ) * bond i j a (σ x) (σ y)) * W σ)
      (Real.exp (q * Real.cosh a) * B) := by
  let f := coord i j
  let g (s : Spin N) := conj (f s)
  let r := q * (Real.exp a / 2)
  let s := q * (Real.exp (-a) / 2)
  have hr : 0 ≤ r := mul_nonneg hq (half_pos (Real.exp_pos _)).le
  have hs : 0 ≤ s := mul_nonneg hq (half_pos (Real.exp_pos _)).le
  have hf : Continuous f := continuous_coord i j
  have hg : Continuous g := Complex.continuous_conj.comp hf
  have hF : ∀ s, ‖f s‖ ≤ 1 := norm_coord_le hij
  have hG : ∀ s, ‖g s‖ ≤ 1 := by simpa only [g, Complex.norm_conj] using hF
  have h1 := h.tilt hW hr hg hf hG hF
  have hc : Continuous fun σ => Complex.exp ((r : ℂ) * (g (σ x) * f (σ y))) * W σ :=
    (continuous_const.mul ((hg.comp (continuous_apply x)).mul
      (hf.comp (continuous_apply y)))).cexp.mul hW
  have h2 := h1.tilt hc hs hf hg hF hG
  have hq' : q * Real.cosh a = s + r := by rw [Real.cosh_eq]; unfold s r; ring
  have hd (σ : T → Spin N) : (q : ℂ) * bond i j a (σ x) (σ y) =
      (s : ℂ) * (f (σ x) * g (σ y)) + (r : ℂ) * (g (σ x) * f (σ y)) := by
    unfold s r g f bond
    push_cast
    ring
  simp only [hd, Complex.exp_add, hq', Real.exp_add, mul_assoc]
  exact h2

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trace
end
