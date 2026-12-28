module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Replace.Amplitude
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound.Unique
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Definition

/-!
# The pair in the presence of arbitrary insertions

Expand the determinant in a mixed word. In a limit of the lattice words
it becomes the continuum pair at a fixed half-width. The remaining
insertions can be currents or spins.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Replace

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Response (mesh mesh_val mesh_vanishing)
open Stress.Fixed.Gap.Screen.Flow (atom atom_local BoundedPrediction)
open PointSplitting (displacement reach)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ} {G : Mixed}
    {i : Fin 3} {q k : ℕ}
    {H : Mixed} {n : ℕ} {a : ℕ → Spacing} {p : ℕ → ℕ} {h₀ : ℝ} {l : Fin n → Label}

open Lattice.Bound (IsLimit)
open StatisticalMechanics (Stiffness.Ward.continuous_current Stiffness.Ward.continuous_site
  Stiffness.Ward.integrable_of_continuous)

/-- A word with one local insertion at x and labels l at the other sites. -/
def insertion (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (b : Spacing) (X : Observable) (l : Fin n → Label) (x : Site) (y : Fin n → Site) : ℝ :=
  b.val⁻¹ ^ 2 * ∫ σ, X (QFTInfra.Lattice.MaximalCorrelation.translate x σ) * ∏ j, observable z b (l j) (y j) σ ∂ν.toMeasure

theorem spin_apply (z : Spacing → Spacing) (b : Spacing) (c : Fin 2) (x : Site)
    (σ : SpinConfiguration 2) : observable z b (spin c) x σ = (z b).val * (σ x).val c := by
  simp [observable, spin, spinValue, Pi.single_apply]

theorem continuous_observable (z : Spacing → Spacing) (b : Spacing) (l : Label) (x : Site) :
    Continuous (observable z b l x) := by
  rcases l with v | ⟨_, u⟩
  · refine continuous_const.mul (continuous_finsetSum _ fun c _ => continuous_const.mul ?_)
    exact (EuclideanSpace.proj (𝕜 := ℝ) c).continuous.comp (Stiffness.Ward.continuous_site x)
  · exact continuous_const.mul (continuous_finsetSum _ fun c _ => continuous_const.mul
      (Stiffness.Ward.continuous_current c x))

theorem continuous_word (z : Spacing → Spacing) (b : Spacing) (l : Fin n → Label)
    (y : Fin n → Site) : Continuous fun σ => ∏ j, observable z b (l j) (y j) σ :=
  continuous_finsetProd _ fun j _ => continuous_observable z b (l j) (y j)

/-- One bond in the notation of a local insertion. -/
theorem insertion_atom (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (b : Spacing) (i : Fin 3) (l : Fin n → Label) (x : Site) (y : Fin n → Site) :
    insertion ν z b (atom i) l x y =
      latticeCorrelation ν (observable z) b (Fin.cons (vector i) l) (Fin.cons x y) := by
  rw [insertion, latticeCorrelation, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  have h : observable z b (vector i) x σ = b.val⁻¹ ^ 2 * atom i (QFTInfra.Lattice.MaximalCorrelation.translate x σ) := by
    change b.val⁻¹ ^ 2 * ∑ j, (Pi.single i 1 : Point 2) j * Current.bond betaChi j x σ = _
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul])
      (fun hj => (hj (Finset.mem_univ i)).elim), Pi.single_eq_same, one_mul,
      PointSplitting.atom_translate]
  rw [h, mul_assoc]

/-- The determinant is a difference of two words with two more spins. -/
theorem insertion_split (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (b : Spacing) (B : ℝ) (i : Fin 3) (q : ℕ) (l : Fin n → Label) (x : Site) (y : Fin n → Site) :
    insertion ν z b (split ν B i q) l x y =
      b.val⁻¹ ^ 2 * strength ν B i q / (z b).val ^ 2 *
        (latticeCorrelation ν (observable z) b (Fin.cons (spin 0) (Fin.cons (spin 1) l))
            (Fin.cons (x - along i q) (Fin.cons (x + along i q) y)) -
          latticeCorrelation ν (observable z) b (Fin.cons (spin 1) (Fin.cons (spin 0) l))
            (Fin.cons (x - along i q) (Fin.cons (x + along i q) y))) := by
  have hz : (z b).val ≠ 0 := (z b).property.ne'
  have hc (c d : Fin 2) : latticeCorrelation ν (observable z) b
      (Fin.cons (spin c) (Fin.cons (spin d) l))
      (Fin.cons (x - along i q) (Fin.cons (x + along i q) y)) =
      ∫ σ, ∏ j : Fin (n + 2), observable z b
        ((Fin.cons (spin c) (Fin.cons (spin d) l) : Fin (n + 2) → Label) j)
        ((Fin.cons (x - along i q) (Fin.cons (x + along i q) y) : Fin (n + 2) → Site) j) σ
          ∂ν.toMeasure := rfl
  rw [hc, hc, ← integral_sub (Stiffness.Ward.integrable_of_continuous (continuous_word z b _ _))
    (Stiffness.Ward.integrable_of_continuous (continuous_word z b _ _)), insertion,
    ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [Fin.prod_univ_succ (n := n + 1), Fin.prod_univ_succ (n := n), Fin.cons_zero,
    Fin.cons_succ, spin_apply, split, det, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    QFTInfra.Lattice.MaximalCorrelation.translate,
    ← sub_eq_add_neg]
  have key (e s r P A₀ B₁ A₁ B₀ : ℝ) (hr : r ≠ 0) : e ^ 2 * (s * (A₀ * B₁ - A₁ * B₀) * P) =
      e ^ 2 * s / r ^ 2 * (r * A₀ * (r * B₁ * P) - r * A₁ * (r * B₀ * P)) := by
    field_simp
  exact key _ _ _ _ _ _ _ _ hz

theorem insertion_error (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (b : Spacing) (B : ℝ) (i : Fin 3) (q : ℕ) (l : Fin n → Label) (x : Site) (y : Fin n → Site) :
    insertion ν z b (error ν B i q) l x y =
      insertion ν z b (atom i) l x y - insertion ν z b (split ν B i q) l x y := by
  have hw := continuous_word z b l y
  have hi {X : Observable} (hX : IsBoundedObservable X) : Integrable
      (fun σ => X (QFTInfra.Lattice.MaximalCorrelation.translate x σ) * ∏ j, observable z b (l j) (y j) σ) ν.toMeasure := by
    obtain ⟨C, hC⟩ := hX.2
    have hm : Measurable (QFTInfra.Lattice.MaximalCorrelation.translate x :
        SpinConfiguration 2 → SpinConfiguration 2) :=
      Measurable.of_eval fun u => measurable_pi_apply (x + u)
    refine (Stiffness.Ward.integrable_of_continuous hw).bdd_mul (c := C)
      (hX.1.comp hm).aestronglyMeasurable
      (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hC _))
  rw [insertion, insertion, insertion, ← mul_sub,
    ← integral_sub (hi (atom_local i).bounded) (hi (split_bounded ν B i q))]
  simp only [error, Pi.sub_apply, sub_mul]

/-- At a fixed half-width h₀ the lattice pair has the continuum value. -/
theorem split_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hH : IsLimit ν z a H) (ha : Vanishing a)
    (hh : 0 < h₀) (hp : Tendsto (fun k => (a k).val * (p k : ℝ)) atTop (𝓝 h₀)) (B : ℝ)
    (i : Fin 3) {c : Point 2} {y : Config 2 n}
    (hi : Function.Injective (Fin.cons (c - h₀ • axis i) (Fin.cons (c + h₀ • axis i) y)))
    {x : ℕ → Site} {s : ℕ → Fin n → Site}
    (hx : Tendsto (fun k => position (a k) (x k)) atTop (𝓝 c))
    (hs : Tendsto (fun k => position (a k) ∘ s k) atTop (𝓝 y)) :
    Tendsto (fun k => insertion ν z (a k) (split ν B i (p k)) l (x k) (s k)) atTop
      (𝓝 (Multiple.splitPair H Δ B h₀ (axis i) c l y)) := by
  have hw : Tendsto (fun k => (a k).val * ((2 * p k : ℕ) : ℝ)) atTop (𝓝 (2 * h₀)) := by
    refine (hp.const_mul 2).congr fun k => ?_
    push_cast
    ring
  have hq : Tendsto (fun k => position (a k) (along i (p k))) atTop (𝓝 (h₀ • axis i)) :=
    (hp.smul_const (axis (d := 2) i)).congr fun k => (position_along _ _ _).symm
  have hsub (k : ℕ) : position (a k) (x k - along i (p k)) =
      position (a k) (x k) - position (a k) (along i (p k)) := by
    funext j
    simp [position, mul_sub]
  have hadd (k : ℕ) : position (a k) (x k + along i (p k)) =
      position (a k) (x k) + position (a k) (along i (p k)) := by
    funext j
    simp [position, mul_add]
  have hc : Tendsto (fun k => position (a k) ∘
      (Fin.cons (x k - along i (p k)) (Fin.cons (x k + along i (p k)) (s k)) : Fin (n + 2) → Site))
      atTop (𝓝 (Fin.cons (c - h₀ • axis i) (Fin.cons (c + h₀ • axis i) y))) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
    · exact (hx.sub hq).congr fun k => (hsub k).symm
    · exact (hx.add hq).congr fun k => (hadd k).symm
    · exact tendsto_pi_nhds.mp hs j
  have h₁ := hH.tendsto (Fin.cons (spin 0) (Fin.cons (spin 1) l)) hi hc
  have h₂ := hH.tendsto (Fin.cons (spin 1) (Fin.cons (spin 0) l)) hi hc
  simp only [insertion_split]
  exact (strength_limit hν hS h ha (by positivity) hw B i).mul (h₁.sub h₂)

/-- The reading of the bond minus the pair at a fixed half-width. -/
theorem error_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hH : IsLimit ν z a H) (ha : Vanishing a)
    (hh : 0 < h₀) (hp : Tendsto (fun k => (a k).val * (p k : ℝ)) atTop (𝓝 h₀)) (B : ℝ)
    (i : Fin 3) {c : Point 2} {y : Config 2 n} (hc : Function.Injective (Fin.cons c y))
    (hi : Function.Injective (Fin.cons (c - h₀ • axis i) (Fin.cons (c + h₀ • axis i) y)))
    {x : ℕ → Site} {s : ℕ → Fin n → Site}
    (hx : Tendsto (fun k => position (a k) (x k)) atTop (𝓝 c))
    (hs : Tendsto (fun k => position (a k) ∘ s k) atTop (𝓝 y)) :
    Tendsto (fun k => insertion ν z (a k) (error ν B i (p k)) l (x k) (s k)) atTop
      (𝓝 (H (n + 1) (Fin.cons (vector i) l) (Fin.cons c y) -
        Multiple.splitPair H Δ B h₀ (axis i) c l y)) := by
  have hv : Tendsto (fun k => position (a k) ∘ (Fin.cons (x k) (s k) : Fin (n + 1) → Site)) atTop
      (𝓝 (Fin.cons c y)) :=
    tendsto_pi_nhds.mpr fun j => Fin.cases hx (fun j => tendsto_pi_nhds.mp hs j) j
  simp only [insertion_error, insertion_atom]
  exact (hH.tendsto (Fin.cons (vector i) l) hc hv).sub
    (split_limit hν hS h hH ha hh hp B i hi hx hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Replace
end
