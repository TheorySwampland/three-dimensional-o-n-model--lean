module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Square.Kernel
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Square.Flip
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Projection

/-! The edge computation for two copies of one circle plane,
infrared/plane-pair.md, computation in each block, and the conditions on the
remaining coordinates used in non-gaussianity/reconnect/product.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Square

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical.Charge
open scoped InnerProductSpace

/-- The two copies of one edge with radii `m ± e d` and phases given by the
quotient and the product. -/
def edge (m d m' d' : ℝ) (e f : ℤˣ) (a b : Circle) : ℝ :=
  (m + unit e * d) * (m' + unit f * d') * XY.re (a/b) +
    (m - unit e * d) * (m' - unit f * d') * XY.re (a*b)

theorem edge_split {X : Type*} [TopologicalSpace X] {m d m' d' : ℝ} (hm : 0 ≤ m) (hd : 0 ≤ d)
    (hm' : 0 ≤ m') (hd' : 0 ≤ d') {e f : X → ℤˣ} {a : X → Circle}
    (he : Continuous e) (hf : Continuous f) (ha : Continuous a) :
    Split fun x y => edge m d m' d' (e x * e y) (f x * f y) (a x) (a y) := by
  have ue := continuous_unit.comp he
  have uf := continuous_unit.comp hf
  have cr := XY.continuous_re.comp ha
  have ci := XY.continuous_im.comp ha
  have h1 := (Split.single cr).smul (mul_nonneg zero_le_two (mul_nonneg hm hm'))
  have h2 := (Split.single ((ue.mul uf).mul cr)).smul (mul_nonneg zero_le_two (mul_nonneg hd hd'))
  have h3 := (Split.single (uf.mul ci)).smul (mul_nonneg zero_le_two (mul_nonneg hm hd'))
  have h4 := (Split.single (ue.mul ci)).smul (mul_nonneg zero_le_two (mul_nonneg hd hm'))
  convert ((h1.add h2).add h3).add h4 using 3
  simp only [edge,XY.real_div,XY.real_mul,unit_mul,Function.comp_apply,Pi.mul_apply]
  ring

variable {N : ℕ+} {i j : Fin N} {Y : Type} [Group Y] [TopologicalSpace Y] [MeasurableSpace Y]

/-- The label of one site: a sign, a phase and a transverse label. -/
abbrev Label (Y : Type) := ℤˣ × Circle × Y

/-- The motions of two transverse points that make the transverse energy of
two copies a finite sum of products. -/
structure IsBlock (ν : Measure Y) (turn : Y → Y → Disc i j × Disc i j → Disc i j × Disc i j)
    (good : Set (Disc i j × Disc i j)) : Prop where
  continuous : Continuous fun q : (Y × Y) × (Disc i j × Disc i j) => turn q.1.1 q.1.2 q.2
  preserving : MeasurePreserving
    (fun q : (Y × Y) × (Disc i j × Disc i j) => turn q.1.1 q.1.2 q.2)
    ((ν.prod ν).prod ((discLaw i j).prod (discLaw i j))) ((discLaw i j).prod (discLaw i j))
  first : ∀ a b p, ‖(turn a b p).1.val‖ = ‖p.1.val‖
  second : ∀ a b p, ‖(turn a b p).2.val‖ = ‖p.2.val‖
  order : ∀ p ∈ good, ‖p.1.val‖ ≤ ‖p.2.val‖
  normal : ∀ p, ∃ (e : ℤˣ) (t : Y), ∃ q ∈ good,
    ∀ f a b, turn a b (flip f p) = turn (t*a) b (flip (e*f) q)
  split : ∀ p ∈ good, ∀ q ∈ good, Split fun x y : (ℤˣ × Y) × (ℤˣ × Y) =>
    ⟪(turn x.1.2 y.1.2 (flip (x.1.1*y.1.1) p)).1.val,
      (turn x.2.2 y.2.2 (flip (x.2.1*y.2.1) q)).1.val⟫_ℝ +
    ⟪(turn x.1.2 y.1.2 (flip (x.1.1*y.1.1) p)).2.val,
      (turn x.2.2 y.2.2 (flip (x.2.1*y.2.1) q)).2.val⟫_ℝ

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Square
end
