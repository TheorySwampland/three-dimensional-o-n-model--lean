module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Window
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

/-!
# Backward propagation for a tangential lattice translation

For one movement of one arm in the cross-box argument, the normal gap
is proportional to the scale. Its two bounding reflection squares control
every transverse difference with geometric decay in the order. Finite
difference recursion then propagates vanishing from the terminal interval
to the original pairing, uniformly in the choice of local readings.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

private theorem half_gap {w n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hw : ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, c * n j ≤ (w j : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, c * n j ≤ ((2 * (w j / 2) : ℕ) : ℝ) := by
  obtain ⟨c,hc,hw⟩ := hw
  refine ⟨c / 2,half_pos hc,?_⟩
  have ht : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  filter_upwards [hw,ht.eventually (eventually_ge_atTop (2 / c))] with j hj he
  have hh : (w j : ℝ) ≤ ((2 * (w j / 2) : ℕ) : ℝ) + 1 :=
    by exact_mod_cast (show w j ≤ 2 * (w j / 2) + 1 by omega)
  linarith only [hj,hh,(div_le_iff₀ hc).mp he]

private theorem pair_eq (ν : ProbabilityMeasure (SpinConfiguration 2))
    (i : Fin 3) (h : ℤ) (X : Observable) :
    pair ν i h X X = ∫ σ, X σ * X (σ ∘ axisReflection i (2*h)) ∂ν.toMeasure := by
  unfold pair raw flip Normal.reflect
  rw [Normal.axis_mirror]
  rfl

/-- Tangential translation with a proportional normal gap, as used in the
separate arm test in (8). The two bounds need hold only eventually. -/
theorem propagation (hν : IsFreeBoundaryState betaChi ν)
    (n : ℕ → ℕ) (hn : Tendsto n atTop atTop) (X Y : ℕ → Observable)
    (hX : ∀ j, IsBoundedObservable (X j)) (hY : ∀ j, IsBoundedObservable (Y j))
    (hfinite : ∀ j, ∃ A B : Finset Site,
      DependsOn (X j) (A : Set Site) ∧ DependsOn (Y j) (B : Set Site))
    {i k : Fin 3} (hik : i ≠ k) (w : ℕ → ℕ) (u : ℕ → ℤ)
    (hw : ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, c * n j ≤ (w j : ℝ))
    (hx : ∀ᶠ j in atTop, DependsOn (X j) {x | x i ≤ u j - w j})
    (hy : ∀ᶠ j in atTop, DependsOn (Y j) {x | u j + w j ≤ x i})
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop,
      (∫ σ, X j σ * X j (σ ∘ axisReflection i (2 * (u j - (↑(w j / 2) : ℤ)))) ∂ν.toMeasure) ≤ C ∧
      (∫ σ, Y j σ * Y j (σ ∘ axisReflection i (2 * (u j + (↑(w j / 2) : ℤ)))) ∂ν.toMeasure) ≤ C)
    (he : ∀ t : ℕ → ℕ, (∀ᶠ j in atTop, 10 * n j ≤ t j ∧ t j ≤ 11 * n j) →
      Tendsto (fun j => ∫ σ, X j σ *
        Y j (QFTInfra.Lattice.MaximalCorrelation.translate (Pi.single k (t j : ℤ)) σ) ∂ν.toMeasure)
        atTop (𝓝 0)) :
    Tendsto (fun j => ∫ σ, X j σ * Y j σ ∂ν.toMeasure) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := hb
  let f := fun j => correlation ν k (X j) (Y j)
  have hd : GeometricDifferences f (fun j => 2 * (w j / 2)) ratioCost C := by
    filter_upwards [hx,hy,hb] with j h₁ h₂ h₃
    obtain ⟨S,T,hS,hT⟩ := hfinite j
    let l := u j - (↑(w j / 2) : ℤ)
    let h := u j + (↑(w j / 2) : ℤ)
    have hlow : Local (lower i l) (X j) := by
      refine (Local.of_finite (hX j) hS h₁).mono ?_
      intro x hxx
      change x i ≤ u j - w j at hxx
      change x i ≤ u j - (↑(w j / 2) : ℤ)
      omega
    have hhigh : Local (upper i h) (Y j) := by
      refine (Local.of_finite (hY j) hT h₂).mono ?_
      intro x hxx
      change u j + w j ≤ x i at hxx
      change u j + (↑(w j / 2) : ℤ) ≤ x i
      omega
    intro m d t _ hd hgap
    refine correlation_bound (NonGaussian.Threshold.reflected hν).1 hik hlow hhigh hC.le
      ((pair_eq ν i l _).le.trans h₃.1) ((pair_eq ν i h _).le.trans h₃.2) m t hd ?_
    unfold l h
    omega
  have hlim := hd.origin hn hC (half_gap hn hw) he
  simpa only [f,correlation,Nat.cast_zero,Pi.single_zero,
    QFTInfra.LatticeMaximalCorrelation.shift_zero,raw] using hlim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide
end
