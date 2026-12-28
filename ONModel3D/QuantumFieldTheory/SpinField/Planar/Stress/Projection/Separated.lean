module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Bound

/-!
# Reduction of the separated problem by internal symmetry

Any selected set of magnetic components must occur an even number of
times. The vacuum and single-slot formulas are exact. All cancellations
persist after arbitrary lists of physical forward differences and the
corresponding continuum derivatives.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Scaling Filter MeasureTheory
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction Construction
open scoped Topology

/-- Every selected set of magnetic labels occurs with even multiplicity. -/
def Balanced {n : ℕ} (s : Fin n → Slot) : Prop :=
  ∀ p : Fin 2 → Bool, Even (Color.count p (continuumLabel ∘ label ∘ s))

variable {n : ℕ}

theorem differences_vanish {F : (Fin n → Site) → ℝ} (h : ∀ x, F x = 0)
    (b : Spacing) (I : List (Fin n × Fin 3)) (x : Fin n → Site) :
    differences b I F x = 0 := by
  induction I generalizing x with
  | nil => exact h x
  | cons p I ih =>
    change (differences b I F (x + Pi.single p.1 (Pi.single p.2 1)) -
      differences b I F x) / b.val = 0
    rw [ih, ih, sub_zero, zero_div]

theorem derivatives_vanish {F : Config 2 n → ℝ} (h : ∀ y, Function.Injective y → F y = 0)
    (I : List (Fin n × Fin 3)) (y : Config 2 n) (hy : Function.Injective y) :
    derivatives I F y = 0 := by
  induction I generalizing y with
  | nil => exact h y hy
  | cons p I ih =>
    have he : derivatives I F =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(isOpen_injective_config n).mem_nhds hy] with x hx
      exact ih x hx
    change fderiv ℝ (derivatives I F) y (Pi.single p.1 (Pi.single p.2 1)) = 0
    rw [he.fderiv_eq, fderiv_const_apply]
    rfl

variable {μ : FieldLaw 2} {K : Kernel 2} {M : MomentFamily 2}
    {G : ScalarStressKernel 2 (Fin 2)} {Δ B : ℝ} {T : Insertion}

theorem correlations_empty (hm : RepresentsCompactMoments μ K)
    (ht : IsConformalStressTensor μ K Δ B G T) (l : Fin 0 → Label) (x : Config 2 0) :
    correlations G 0 l x = 1 := by
  let u : Fin 0 → Fin 2 := Fin.elim0
  have hl : continuumLabel ∘ l = .inl ∘ u := Subsingleton.elim _ _
  rw [correlations, hl, ht.magnetization _ _ _ (Function.injective_of_subsingleton _)]
  have hv : (volume : Measure (Config 2 0)) = Measure.dirac x :=
    Measure.volume_pi_eq_dirac (x := x)
  have he := (hm 0 u (fun _ => 0) (fun i => Fin.elim0 i)).2
  simpa [mixedMoment, hv] using he.symm

theorem correlations_single (ho : OrthogonalLaw μ) (hm : RepresentsMoments μ M)
    (hk : RepresentsSeparated M K) (hu : UnitTwoPoint K Δ)
    (ht : IsConformalStressTensor μ K Δ B G T) (l : Fin 1 → Label) (x : Config 2 1) :
    correlations G 1 l x = 0 := by
  unfold correlations
  have hl : continuumLabel ∘ l = ![continuumLabel (l 0)] := by
    funext i
    fin_cases i
    rfl
  rw [hl]
  cases l 0 with
  | spin i =>
    exact ht.color_odd ho hm hk (fun _ => true) _
      (by simp [Color.count, Color.selected, continuumLabel]) x (Function.injective_of_subsingleton _)
  | tensor A => exact ht.onePoint hu A x

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {W : JointDistribution 2 (Fin 2)}

theorem separated_iff_balanced (hν : IsFreeBoundaryState betaChi ν)
    (hc : IsConformalScalingLimit ν S z μ M W K Δ) (ht : IsConformalStressTensor μ K Δ B G T)
    (D : Calibration) (a : ℕ → Spacing) :
    Separated ν Δ B z D (correlations G) a ↔
    ∀ n : ℕ, 2 ≤ n → ∀ s : Fin n → Slot, Balanced s → (∀ i, Allowed D a (s i)) →
      ∀ (I : List (Fin n × Fin 3)) (L : Set (Config 2 n)), IsCompact L →
      (∀ y ∈ L, Function.Injective y) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ x : Fin n → Site,
        let y := position (a k) ∘ x
        y ∈ L → |differences (a k) I (word ν Δ B z D (a k) k s) x -
          (∏ i, coefficient D (s i)) * derivatives I (correlations G n (label ∘ s)) y| < ε := by
  refine ⟨fun h m _ s _ => h m s, ?_⟩
  intro h m s hs I L hL hi ε hε
  by_cases hb : Balanced s
  · by_cases hm : 2 ≤ m
    · exact h m hm s hb hs I L hL hi ε hε
    interval_cases m
    · cases I with
      | nil =>
        refine Eventually.of_forall fun k x _ => ?_
        simpa [differences, derivatives, word, correlations_empty hc.moments ht] using hε
      | cons p _ => exact Fin.elim0 p.1
    · refine Eventually.of_forall fun k x hx => ?_
      have hg (y : Config 2 1) (_ : Function.Injective y) :=
        correlations_single hc.internal hc.reconstruction.1 hc.separated hc.normalization ht
          (label ∘ s) y
      rw [differences_vanish (word_single hν Δ B z (a k) k hs),
        derivatives_vanish hg I _ (hi _ hx), mul_zero, sub_zero, abs_zero]
      exact hε
  · obtain ⟨p, hp⟩ := not_forall.mp hb
    have he := Nat.not_even_iff_odd.mp hp
    refine Eventually.of_forall fun k x hx => ?_
    have hg (y : Config 2 m) (hy : Function.Injective y) :
        correlations G m (label ∘ s) y = 0 :=
      ht.color_odd hc.internal hc.reconstruction.1 hc.separated p _ he y hy
    rw [differences_vanish (word_odd hν Δ B z (a k) k hs p he),
      derivatives_vanish hg I _ (hi _ hx), mul_zero, sub_zero, abs_zero]
    exact hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
