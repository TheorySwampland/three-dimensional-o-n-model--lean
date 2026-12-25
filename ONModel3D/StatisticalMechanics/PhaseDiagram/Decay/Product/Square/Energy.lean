module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Square.Reading

/-! The energy and the reading of the two copies over transverse pairs in
normal order, non-gaussianity/reconnect/product.md, section on finite
graphs. Both are finite sums of products of independent labels, so their
label average is nonnegative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Square

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical.Charge
open LayerBridge.Capacity (exchange)
open scoped InnerProductSpace ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {Y I E : Type}
  {turn : Y → Y → Disc i j × Disc i j → Disc i j × Disc i j} {good : Set (Disc i j × Disc i j)}

/-- Half the sum of the two radii. -/
def middle (p : Disc i j × Disc i j) : ℝ := (discRadius p.1 + discRadius p.2)/2

/-- Half the difference of the two radii. -/
def spread (p : Disc i j × Disc i j) : ℝ := (discRadius p.1 - discRadius p.2)/2

theorem middle_nonneg (p : Disc i j × Disc i j) : 0 ≤ middle p :=
  div_nonneg (add_nonneg (discRadius_nonneg _) (discRadius_nonneg _)) zero_le_two

theorem radius_first (e : ℤˣ) (p : Disc i j × Disc i j) :
    discRadius (flip e p).1 = middle p + unit e * spread p := flip_first e p discRadius

theorem radius_second (e : ℤˣ) (p : Disc i j × Disc i j) :
    discRadius (flip e p).2 = middle p - unit e * spread p := flip_second e p discRadius

theorem radius_mul (e : ℤˣ) (p : Disc i j × Disc i j) :
    discRadius (flip e p).1 * discRadius (flip e p).2 = discRadius p.1 * discRadius p.2 := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> simp [flip,mul_comm]

theorem radius_congr {p q : Disc i j} (h : ‖p.val‖ = ‖q.val‖) : discRadius p = discRadius q := by
  unfold discRadius
  rw [h]

variable [Group Y] [TopologicalSpace Y] [MeasurableSpace Y] {ν : Measure Y}

theorem spread_nonneg (hb : IsBlock ν turn good) {p : Disc i j × Disc i j} (hp : p ∈ good) :
    0 ≤ spread p := by
  refine div_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt ?_)) zero_le_two
  exact sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) (hb.order p hp) 2) 1

/-- The transverse energy of one edge. -/
def cross (turn : Y → Y → Disc i j × Disc i j → Disc i j × Disc i j) (p q : Disc i j × Disc i j)
    (x y : (ℤˣ × Y) × (ℤˣ × Y)) : ℝ :=
  ⟪(turn x.1.2 y.1.2 (flip (x.1.1*y.1.1) p)).1.val,
      (turn x.2.2 y.2.2 (flip (x.2.1*y.2.1) q)).1.val⟫_ℝ +
    ⟪(turn x.1.2 y.1.2 (flip (x.1.1*y.1.1) p)).2.val,
      (turn x.2.2 y.2.2 (flip (x.2.1*y.2.1) q)).2.val⟫_ℝ

theorem inner_site (h : i ≠ j) (hb : IsBlock ν turn good) (x y x' y' : Label Y)
    (p q : Disc i j × Disc i j) :
    ⟪(site h turn x y p).1.val,(site h turn x' y' q).1.val⟫_ℝ +
      ⟪(site h turn x y p).2.val,(site h turn x' y' q).2.val⟫_ℝ =
    edge (middle p) (spread p) (middle q) (spread q) (x.1*y.1) (x'.1*y'.1)
      (x.2.1/x'.2.1) (y.2.1/y'.2.1) +
    cross turn p q ((x.1,x.2.2),(x'.1,x'.2.2)) ((y.1,y.2.2),(y'.1,y'.2.2)) := by
  have hr (a b : Circle) : ((a : ℂ) * conj (b : ℂ)).re = XY.re (a/b) := by
    rw [← Circle.coe_inv_eq_conj,← Circle.coe_mul,← div_eq_mul_inv]
    rfl
  simp only [site,inner_joinSpin,hr,cross,edge,radius_congr (hb.first _ _ _),
    radius_congr (hb.second _ _ _),radius_first,radius_second,div_div_div_comm x.2.1,
    mul_div_mul_comm x.2.1]
  ring

variable [Fintype E] (u v : E → I) (J : E → ℝ)

/-- The common energy kernel of the two copies. -/
def kernel (turn : Y → Y → Disc i j × Disc i j → Disc i j × Disc i j) (q : I → Disc i j × Disc i j)
    (x y : I → Label Y) : ℝ :=
  ∑ e, J e * (edge (middle (q (u e))) (spread (q (u e))) (middle (q (v e))) (spread (q (v e)))
      ((x (u e)).1*(y (u e)).1) ((x (v e)).1*(y (v e)).1)
      ((x (u e)).2.1/(x (v e)).2.1) ((y (u e)).2.1/(y (v e)).2.1) +
    cross turn (q (u e)) (q (v e)) (((x (u e)).1,(x (u e)).2.2),((x (v e)).1,(x (v e)).2.2))
      (((y (u e)).1,(y (u e)).2.2),((y (v e)).1,(y (v e)).2.2)))

theorem energy_pattern (h : i ≠ j) (hb : IsBlock ν turn good) (q : I → Disc i j × Disc i j)
    (x y : I → Label Y) :
    exchange u v J (pattern h turn x y q).1 + exchange u v J (pattern h turn x y q).2 =
      kernel u v J turn q x y := by
  rw [exchange,exchange,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← mul_add]
  exact congrArg (J e * ·) (inner_site h hb _ _ _ _ _ _)

theorem kernel_split (hb : IsBlock ν turn good) (hJ : 0 ≤ J) {q : I → Disc i j × Disc i j}
    (hq : ∀ a, q a ∈ good) : Split (kernel u v J turn q) := by
  refine Split.sum _ fun e => Split.smul (hJ e) (Split.add ?_ ?_)
  · exact edge_split (middle_nonneg _) (spread_nonneg hb (hq _)) (middle_nonneg _)
      (spread_nonneg hb (hq _)) (e := fun x : I → Label Y => (x (u e)).1)
      (f := fun x => (x (v e)).1) (a := fun x => (x (u e)).2.1/(x (v e)).2.1)
      (by fun_prop) (by fun_prop) (by fun_prop)
  · exact Split.comp (hb.split _ (hq (u e)) _ (hq (v e)))
      (r := fun x : I → Label Y => (((x (u e)).1,(x (u e)).2.2),((x (v e)).1,(x (v e)).2.2)))
      (by fun_prop)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Square
end
