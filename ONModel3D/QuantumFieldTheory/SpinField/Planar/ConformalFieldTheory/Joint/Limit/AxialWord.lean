module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Limit.Axial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Limit.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Limit.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact.Cells
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Polarization

/-!
# Lattice words with one determinant

The splitting of a current consists of two pairs with opposite signs.
On the lattice they form a single local observable, read at one end of
the pair. The derivatives of a limit kernel are linear in the current
polarization.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Limit

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Stress (position)
open Stress.Fixed Stress.Fixed.Construction
open Current.Lattice.PointSplitting (derivatives_combination)
open Joint.Compact (insertion observable_insertion)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {U : LocalTensor} {a : ℕ → Spacing} {G : Mixed} {n : ℕ} {Δ B h : ℝ} {v : Point 2}

/-- The two terms of the determinant in a splitting of the current. -/
def axialLegs (Δ B h : ℝ) (v : Point 2) : Legs (Fin 2) where
  weight := ![axialScale Δ B h, -axialScale Δ B h]
  arm := fun _ => -(h • v)
  first := ![0, 1]
  second := ![1, 0]

theorem axialLegs_split (G : Mixed) (Δ B h : ℝ) (v : Point 2) (l : Fin n → Label) :
    (axialLegs Δ B h v).split G l = splitPair G Δ B h v l := by
  funext x
  simp only [Legs.split, Fin.sum_univ_two, axialLegs, Legs.label, ends, splitPair, axialScale,
    Matrix.cons_val_zero, Matrix.cons_val_one, sub_neg_eq_add, ← sub_eq_add_neg, neg_mul]
  ring

theorem observable_spin (z : Spacing → Spacing) (U : LocalTensor) (b : Spacing) (c : Fin 2)
    (p : Site) (σ : SpinConfiguration 2) :
    observable z U b (spin c) p σ = (z b).val * (σ p).val c :=
  Current.Lattice.Replace.spin_apply z b c p σ

theorem front_product (z : Spacing → Spacing) (U : LocalTensor) (b : Spacing) (X : Observable)
    (l : Fin n → Label) (u : Fin (n + 1) → Site) (c : Site) (σ : SpinConfiguration 2) :
    ∏ i, front z U b X l i
        (QFTInfra.LatticeMaximalCorrelation.translate
          ((u + Pi.single 0 c : Fin (n + 1) → Site) i) σ) =
      X (QFTInfra.LatticeMaximalCorrelation.translate (u 0 + c) σ) *
        ∏ i, observable z U b (l i) (u i.succ) σ := by
  rw [Fin.prod_univ_succ]
  simp only [front, Fin.cons_zero, Fin.cons_succ, Pi.add_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (Fin.succ_ne_zero _), add_zero, observable_insertion]

/-- Both terms are read from the negative end of the pair. -/
theorem axialLegs_read (hU : IsLocalTensor ν U) (z : Spacing → Spacing) (Δ B h : ℝ)
    (v : Point 2) (b : Spacing) (w : Site) (l : Fin n → Label) (u : Fin (n + 1) → Site) :
    (axialLegs Δ B h v).read ν z U b (fun _ => -w) l u =
      Stress.Fixed.Construction.Transfer.productWord ν
        (front z U b ((axialScale Δ B h * (z b).val ^ 2) • area (w + w)) l)
        (u + Pi.single 0 (-w)) := by
  simp only [Legs.read, Fin.sum_univ_two, latticeCorrelation, ← integral_const_mul]
  rw [← integral_add ((word_integrable hU _ _ _ _).const_mul _)
    ((word_integrable hU _ _ _ _).const_mul _), Stress.Fixed.Construction.Transfer.productWord]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [front_product]
  simp only [Fin.prod_univ_succ (n := n + 1), Fin.prod_univ_succ (n := n), Legs.label, ends,
    axialLegs, Fin.cons_zero, Fin.cons_succ, observable_spin, Matrix.cons_val_zero,
    Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, area,
    Current.Lattice.PointSplitting.cross,
    QFTInfra.LatticeMaximalCorrelation.translate, add_zero, sub_neg_eq_add, Fin.tail]
  rw [show u 0 + -w + (w + w) = u 0 + w by abel]
  let Q : ℝ := ∏ i, observable z U b (l i) (u i.succ) σ
  let A (c : Fin 2) : ℝ := (σ (u 0 + -w)).val c
  let E (c : Fin 2) : ℝ := (σ (u 0 + w)).val c
  change axialScale Δ B h * ((z b).val * A 0 * ((z b).val * E 1 * Q)) +
    -axialScale Δ B h * ((z b).val * A 1 * ((z b).val * E 0 * Q)) =
      axialScale Δ B h * (z b).val ^ 2 * (A 0 * E 1 - A 1 * E 0) * Q
  ring

theorem axial_expand (v : Point 2) : v = ∑ i : Fin 3, v i • axis (d := 2) i := by
  funext j
  simp [axis, Finset.sum_apply, Pi.single_apply]

/-- Derivatives are linear in the polarization of the first slot. -/
theorem IsLimit.axial_derivatives (hG : IsLimit ν z U a G) (ha : Vanishing a)
    (hU : IsLocalTensor ν U) (v : Point 2) (l : Fin n → Label) (I : List (Fin (n + 1) × Fin 3))
    {x : Config 2 (n + 1)} (hx : Function.Injective x) :
    derivatives I (G (n + 1) (Fin.cons (axial v) l)) x =
      ∑ i : Fin 3, v i * derivatives I (G (n + 1) (Fin.cons (axial (axis i)) l)) x := by
  refine (derivatives_eq_on_injective (fun y hy => ?_) I hx).trans
    (derivatives_combination (fun i : Fin 3 => v i)
      (fun i => G (n + 1) (Fin.cons (axial (axis i)) l)) (fun i => hG.smooth _) I hx)
  have h := hG.linear ha hU axial_linear (Fin.cons (axial v) l) 0 hy
  simp only [Fin.update_cons_zero] at h
  have he := congrArg (h.mk' _) (axial_expand v)
  rw [map_sum] at he
  simpa only [IsLinearMap.mk'_apply, map_smul, smul_eq_mul] using he

/-- The derivatives are continuous in the point and in the polarization. -/
theorem IsLimit.axial_continuous (hG : IsLimit ν z U a G) (ha : Vanishing a)
    (hU : IsLocalTensor ν U) (l : Fin n → Label) (I : List (Fin (n + 1) × Fin 3))
    {x : ℕ → Config 2 (n + 1)} {y : Config 2 (n + 1)} (hy : Function.Injective y)
    (hx : Tendsto x atTop (𝓝 y)) {w : ℕ → Point 2} (hw : Tendsto w atTop (𝓝 v)) :
    Tendsto (fun j => derivatives I (G (n + 1) (Fin.cons (axial (w j)) l)) (x j)) atTop
      (𝓝 (derivatives I (G (n + 1) (Fin.cons (axial v) l)) y)) := by
  rw [hG.axial_derivatives ha hU v l I hy]
  refine (tendsto_finsetSum Finset.univ fun i _ => (tendsto_pi_nhds.mp hw i).mul
    ((hG.continuous (Fin.cons (axial (axis i)) l) I hy).tendsto.comp hx)).congr' ?_
  filter_upwards [hx.eventually ((isOpen_injective_config (n + 1)).mem_nhds hy)] with j hj
  exact (hG.axial_derivatives ha hU (w j) l I hj).symm

theorem cell_tendsto (ha : Vanishing a) (x : Point 2) :
    Tendsto (fun k => position (a k) (Scaling.Collision.cell (a k) x)) atTop (𝓝 x) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _)
      (fun k => Current.Lattice.Contact.position_cell (a k) x) ha)

theorem sphere_compact : IsCompact {q : Point 2 | radius q = 1} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_eq Stress.Geometry.continuous_radius continuous_const) ?_
  refine (Metric.isBounded_closedBall (x := (0 : Point 2)) (r := 1)).subset fun q hq => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have h : |q i| ≤ radius q := Real.abs_le_sqrt
    (Finset.single_le_sum (f := fun j => q j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  exact h.trans_eq hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Limit
end
