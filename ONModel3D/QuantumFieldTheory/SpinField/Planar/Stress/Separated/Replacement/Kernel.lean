module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Read

/-!
# Changing a representative of the separated continuum kernel

Each physical derivative is evaluated in the open set of distinct centers.
Thus the representative at coincidences is irrelevant for the lattice
differences. The overlapping test limit uses the same functional T.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {K : Kernel 2} {Δ B : ℝ}
    {G H : ScalarStressKernel 2 (Fin 2)} {T : Insertion} {D : Calibration}
    {a : ℕ → Spacing} {l : Part → ℝ}

/-- No regularity assumption is needed to transport a list of derivatives
on an open configuration set. -/
theorem derivatives_eq_on_injective {n : ℕ} {f g : Config 2 n → ℝ}
    (he : ∀ x, Function.Injective x → f x = g x) (I : List (Fin n × Fin 3))
    {y : Config 2 n} (hy : Function.Injective y) :
    derivatives I f y = derivatives I g y := by
  induction I generalizing y with
  | nil => exact he _ hy
  | cons p I ih =>
    have hh : derivatives I f =ᶠ[𝓝 y] derivatives I g :=
      ((isOpen_injective_config n).eventually_mem (x := y) hy).mono fun _ hu => ih hu
    exact congrArg (fun J : Config 2 n →L[ℝ] ℝ =>
      J (Pi.single p.1 (Pi.single p.2 1))) hh.fderiv_eq

theorem separated_congr_kernel (h : Separated ν Δ B z D (correlations G) a)
    (he : ∀ n (u : Fin n → Fin 2 ⊕ Tensor) (x : Config 2 n),
      Function.Injective x → G n u x = H n u x) :
    Separated ν Δ B z D (correlations H) a := by
  intro n s hs I L hL hi ε hε
  have hm : ∀ y, Function.Injective y →
      correlations G n (label ∘ s) y = correlations H n (label ∘ s) y :=
    he n (continuumLabel ∘ (label ∘ s))
  filter_upwards [h n s hs I L hL hi ε hε] with k hk
  intro x
  dsimp only
  intro hy
  rw [← derivatives_eq_on_injective hm I (hi _ hy)]
  exact hk x hy

theorem HasLatticeLimits.congr_kernel (h : HasLatticeLimits ν S z Δ B G T D)
    (he : ∀ n (u : Fin n → Fin 2 ⊕ Tensor) (x : Config 2 n),
      Function.Injective x → G n u x = H n u x) :
    HasLatticeLimits ν S z Δ B H T D := by
  intro b hb
  obtain ⟨hs,hc⟩ := h b hb
  exact ⟨separated_congr_kernel hs he,hc⟩

theorem HasConstantNormalization.congr_kernel
    (h : HasConstantNormalization ν S z Δ B G T D l)
    (he : ∀ n (u : Fin n → Fin 2 ⊕ Tensor) (x : Config 2 n),
      Function.Injective x → G n u x = H n u x) :
    HasConstantNormalization ν S z Δ B H T D l :=
  ⟨h.positive,h.convergence,h.limits.congr_kernel he⟩

theorem IsLatticeStressTensor.congr_kernel
    (h : IsLatticeStressTensor ν S z μ K Δ B G T D)
    (hH : IsConformalStressTensor μ K Δ B H T)
    (he : ∀ n (u : Fin n → Fin 2 ⊕ Tensor) (x : Config 2 n),
      Function.Injective x → G n u x = H n u x) :
    IsLatticeStressTensor ν S z μ K Δ B H T D := by
  refine ⟨hH,h.calibrated,?_,h.limits.congr_kernel he⟩
  obtain ⟨M,hm,hs⟩ := h.reads.2.1
  refine ⟨fun n u => hH.conformal.smooth n (continuumLabel ∘ u),
    ⟨M,hm,representsSeparated_spinSector hs hH.conformal.smooth
      (fun n u y hy => (he n (.inl ∘ u) y hy).symm)⟩,hH.magnetization 4,?_⟩
  intro y hy A E hA ha hE he'
  have hue : continuumLabel ∘ ![Label.tensor A, Label.tensor E] = ![.inr A, .inr E] := by
    funext i
    fin_cases i <;> rfl
  rw [correlations,hue]
  exact hH.twoPoint y hy A E hA ha hE he'

/-- The point-splitting identity fixes every separated word for the same
magnetic kernel. The original calibration is retained. -/
theorem IsLatticeStressTensor.replace_kernel
    (h : IsLatticeStressTensor ν S z μ K Δ B G T D)
    (hH : IsConformalStressTensor μ K Δ B H T) :
    IsLatticeStressTensor ν S z μ K Δ B H T D :=
  h.congr_kernel hH (h.continuum.kernel_unique hH)

theorem HasConstantNormalization.replace_kernel
    (h : HasConstantNormalization ν S z Δ B G T D l)
    (hG : IsConformalStressTensor μ K Δ B G T)
    (hH : IsConformalStressTensor μ K Δ B H T) :
    HasConstantNormalization ν S z Δ B H T D l :=
  h.congr_kernel (hG.kernel_unique hH)

/-- Both lattice statements pass to the new representative with exactly
the same fixed widths, measured factors and limiting constants. -/
theorem IsLatticeStressTensor.replace_normalized
    (h : IsLatticeStressTensor ν S z μ K Δ B G T D)
    (hc : HasConstantNormalization ν S z Δ B G T D l)
    (hH : IsConformalStressTensor μ K Δ B H T) :
    IsLatticeStressTensor ν S z μ K Δ B H T D ∧
      HasConstantNormalization ν S z Δ B H T D l :=
  ⟨h.replace_kernel hH, hc.replace_kernel h.continuum hH⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
