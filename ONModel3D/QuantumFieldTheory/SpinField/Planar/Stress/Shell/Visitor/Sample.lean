module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Splitting.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Uniform

/-!
# Magnetic readings of a physical stencil

The center and all spectator sites may vary. The expansion is exact
at each mesh, even when sites coincide.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Critical.Interaction hiding radius
open Construction QFTInfra.CFT QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ B ε : ℝ} {μ : FieldLaw 2} {S : Scaling.LatticeFamily}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

namespace Visitor

open Insertion.Radial (Index color dir)
open ContactGrid (spinWord)
open scoped InnerProductSpace

variable {m J : ℕ} {a : ℕ → Spacing} {R : ℕ → ℕ+} {t : ℝ}
    {p : Point 2 × Config 2 m} {q : ℕ → Site × (Fin m → Site)}

/-- The position of a distinguished site and its spectator tuple. -/
def locate (b : Spacing) (w : Site × (Fin m → Site)) : Point 2 × Config 2 m :=
  (position b w.1, position b ∘ w.2)

/-- One physical stress contracted against magnetic spectators. -/
def sample (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (b : Spacing) (r : ℕ+) (A : Tensor) (l : Fin m → Fin 2)
    (w : Site × (Fin m → Site)) : ℝ :=
  ∫ σ, stress Δ B b (z b) r.val σ w.1 A * spinWord z b l w.2 σ ∂ν.toMeasure

def labels (l : Fin m → Fin 2) (i : Index) : Fin (m+2) → Fin 2 :=
  Fin.cons (color i) (Fin.cons (color i) l)

def sites (r : ℕ+) (w : Site × (Fin m → Site)) (i : Index) : Fin (m+2) → Site :=
  let v := offset r.val i.1 i.2.1
  Fin.cons (w.1 + v) (Fin.cons (w.1 - v) w.2)

def points (t : ℝ) (p : Point 2 × Config 2 m) (i : Index) : Config 2 (m+2) :=
  let v := (Real.sqrt 2 * t) • dir i
  Fin.cons (p.1 + v) (Fin.cons (p.1 - v) p.2)

theorem sample_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (b : Spacing) (r : ℕ+) (A : Tensor) (l : Fin m → Fin 2)
    (w : Site × (Fin m → Site)) :
    sample ν Δ B z b r A l w =
      ∑ i : Index, Insertion.Radial.coefficient Δ B (Real.sqrt 2 * (Gap.spread b r).val) A i *
        ((z b).val ^ (m+2) * spinMoment ν (labels l i) (sites r w i)) := by
  have hf (i : Index) := ((continuous_spinProduct (N := 2)
    (labels l i) (sites r w i)).integrable_of_hasCompactSupport
      (μ := ν.toMeasure) (.of_compactSpace _)).const_mul ((z b).val ^ (m+2))
  simp only [spinMoment, ← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => (hf i).const_mul _)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [stress, spinWord, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Pi.star_apply, star_trivial, Fintype.sum_prod_type, Insertion.Radial.coefficient, Insertion.Radial.amplitude, color,
    sites, labels, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Gap.spread,
    Finset.prod_mul_distrib, Fin.prod_const, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem tendsto_sites (ht : Tendsto (fun k => (Gap.spread (a k) (R k)).val) atTop (𝓝 t))
    (hq : Tendsto (fun k => locate (a k) (q k)) atTop (𝓝 p)) (i : Index) :
    Tendsto (fun k => position (a k) ∘ sites (R k) (q k) i) atTop (𝓝 (points t p i)) := by
  have hu := (ht.const_mul (Real.sqrt 2)).smul_const (dir i)
  simp only [sites, Stencil.position_cons, position_add_offset, position_sub_offset, mul_assoc]
  exact Stencil.tendsto_cons (hq.fst_nhds.add hu) (Stencil.tendsto_cons (hq.fst_nhds.sub hu) hq.snd_nhds)

theorem split_eq (K : Kernel 2) (Δ B t : ℝ) (A : Tensor) (l : Fin m → Fin 2)
    (p : Point 2 × Config 2 m) :
    splitStress (magneticExtension K) Δ B (Real.sqrt 2 * t) A p.1 (.inl ∘ l) p.2 =
      ∑ i : Index, Insertion.Radial.coefficient Δ B (Real.sqrt 2 * t) A i * K (m+2) (labels l i) (points t p i) := by
  simp only [splitStress, Fintype.sum_prod_type, Insertion.Radial.coefficient, Insertion.Radial.amplitude, color, labels,
    points, dir, Finset.mul_sum, mul_assoc]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => ?_
  rw [← Fin.comp_cons, ← Fin.comp_cons, magneticExtension_spin]

theorem sample_limit (hk : HasSpinKernelLimit ν z K (m+2))
    (ha : Vanishing a) (hp : 0 < t)
    (ht : Tendsto (fun k => (Gap.spread (a k) (R k)).val) atTop (𝓝 t))
    (hq : Tendsto (fun k => locate (a k) (q k)) atTop (𝓝 p))
    (hd : ∀ i, Function.Injective (points t p i)) (Δ B : ℝ) (A : Tensor)
    (l : Fin m → Fin 2) :
    Tendsto (fun k => sample ν Δ B z (a k) (R k) A l (q k)) atTop
      (𝓝 (splitStress (magneticExtension K) Δ B (Real.sqrt 2 * t) A p.1 (.inl ∘ l) p.2)) := by
  simp only [sample_eq, split_eq]
  refine tendsto_finsetSum Finset.univ fun i _ => ?_
  have hh := ((ht.const_mul (Real.sqrt 2)).const_mul 2).rpow_const
    (p := 2 * Δ - 3) (Or.inl (by positivity))
  exact (((hh.div_const 2).const_mul (-(3 * Δ) / (8 * Real.pi * B))).mul_const
    (weight A i.1 i.2.1)).mul
      (hk (labels l i) _ (hd i) a ha _ (tendsto_sites ht hq i))


end Visitor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
