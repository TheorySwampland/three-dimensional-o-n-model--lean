module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Signal.Pressure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Signal.Collision

/-!
# Collision estimate for signed report polynomials

The square estimate is applied only after the exterior cut. We never
insert an absolute value of the unscreened lattice observable in a
magnetic moment expansion.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology InnerProductSpace

variable {ν q : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C D v : ℝ}
    {n : ℕ → ℕ} {m A r : ℕ} {X H : Observable}

open ContactGrid

variable {V : PointSource n} {Y : Finset (Fin m → Site)} {b : Spacing}
    {l : Fin m → Fin 2} {d : ℝ}

def tuples (m : ℕ) (Y : Finset Site) : Finset (Fin m → Site) :=
  Fintype.piFinset fun _ => Y

theorem pairing_polynomial (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hX : IsBoundedObservable X) (z : Spacing → Spacing) (b : Spacing)
    (l : Fin m → Fin 2) (Y : Finset (Fin m → Site)) (p : (Fin m → Site) → ℝ) :
    pairing ν X (polynomial z b l Y p) = ∑ y ∈ Y, p y * pairing ν X (spinWord z b l y) := by
  simp only [pairing, polynomial, Finset.mul_sum, mul_left_comm (X _) (p _)]
  rw [integral_finsetSum _ (fun y _ =>
    ((hX.mul (spinWord_bounded z b l y)).integrable ν).const_mul (p y))]
  simp only [integral_const_mul]

theorem pairing_split (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hX : IsBoundedObservable X) (z : Spacing → Spacing) (b : Spacing)
    (l : Fin m → Fin 2) (Y : Finset (Fin m → Site)) (p f : (Fin m → Site) → ℝ) :
    pairing ν X (polynomial z b l Y p) =
      pairing ν X (polynomial z b l Y (fun x => p x * f x)) +
      pairing ν X (polynomial z b l Y (fun x => p x * (1 - f x))) := by
  simp only [pairing_polynomial ν hX, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Screen.square (w : Screen ν A v V) (hν : IsFreeBoundaryState betaChi ν)
    (z : Spacing → Spacing) (l : Fin m → Fin 2) :
    ∀ᶠ k in atTop, ∀ b : Spacing, ∀ p : (Fin m → Site) → ℝ,
      let Y := tuples m (regionAt A v (n k))
      pairing ν (w.P k) (polynomial z b l Y p) ^ 2 ≤ w.C ^ 2 *
        ∫ σ, polynomial z b (fun _ => 0) Y (fun y => |p y|) σ ^ 2 ∂ν.toMeasure := by
  filter_upwards [w.estimate] with k hk b p Y
  have hY (y) (hy : y ∈ Y) (i) : y i ∈ regionAt A v (n k) := Fintype.mem_piFinset.mp hy i
  obtain ⟨r, q, ⟨φ, hφ, ho⟩, hy, he⟩ := hk
  have hs := polynomial_dependsOn (Y := Y) (q := p) z b l (fun y hy _ => hY y hy)
  have hw := he _ (polynomial_bounded z b l Y p) hs
  have hq := polynomial_outside_le (Y := Y) (q := p) hν hφ ho
    (fun y h _ i => by simpa only [sub_zero] using hy _ (hY y h i)) z b l
  rw [pairing, ← sq_abs]
  have hu := (abs_integral_le_integral_abs (μ := ν.toMeasure)
    (f := fun σ => w.P k σ * polynomial z b l Y p σ))
  simp only [abs_mul] at hu
  refine (pow_le_pow_left₀ (abs_nonneg _) (hu.trans hw) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hq (sq_nonneg _)

theorem Screen.near (w : Screen ν A v V)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hn : Tendsto n atTop atTop)
    (l : Fin m → Fin 2) {g : Fin m → RealTest} (hg : ∀ i, HasCompactSupport ⇑(g i))
    (hgn : ∀ i x, 0 ≤ g i x) (hd : 0 < d) :
    ∀ᶠ r : ℕ in atTop, ∀ᶠ k in atTop, ∀ p : (Fin m → Site) → ℝ,
      let Y := tuples m (regionAt A v (n k))
      let b := mesh (n k)
      (∀ y ∈ Y, |p y| ≤ b.val ^ (3*m) * magneticWeight g (position b ∘ y)) →
      |pairing ν (w.P k) (polynomial z b l Y
        (fun y => p y * (1 - pairMask m r (position b ∘ y))))| < d := by
  let u : Fin m → Fin 2 := fun _ => 0
  have hc := w.positive
  have ha : Vanishing (mesh ∘ n) := mesh_vanishing.comp hn
  have ht := collision_small hν hS h ha (Fin.append u u) (append_compact hg)
    (show 0 < d ^ 2 / w.C ^ 2 by positivity)
  filter_upwards [ht] with r hr
  filter_upwards [hr, w.square hν z l] with k hk he p Y b hp
  let q := fun y => p y * (1 - pairMask m r (position b ∘ y))
  have hq (y) (hy : y ∈ Y) : |q y| ≤ b.val ^ (3*m) *
      ((1 - pairMask m r (position b ∘ y)) * magneticWeight g (position b ∘ y)) := by
    have h' := sub_nonneg.mpr (pairMask_mem_Icc m r (position b ∘ y)).2
    dsimp only [q]
    rw [abs_mul, abs_of_nonneg h', mul_comm (1 - _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hp y hy) h'
  have hs := polynomial_square_le (Mesh.input_of_free hν).positive z u r hg hgn hq
  apply abs_lt_of_sq_lt_sq _ hd.le
  exact ((he b q).trans (mul_le_mul_of_nonneg_left hs (sq_nonneg _))).trans_lt
    ((lt_div_iff₀' (pow_pos hc _)).mp ((le_abs_self _).trans_lt hk))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report
end
