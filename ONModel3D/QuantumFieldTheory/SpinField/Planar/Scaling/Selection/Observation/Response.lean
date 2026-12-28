module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Probe

/-! A separated observation has a derivative made up of separated
observations and a single common two-point correction. This formula
applies at each positive probe variance, before taking any limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation

open Critical NonGaussian Filter MeasureTheory
open FirstZero.Ball (RealWord)
open Speed (spacing)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {t : ℝ} {n : ℕ}

/-- Sum of responses at a frozen choice of field unit. -/
def variation (μ : FieldLaw 2) (l : Fin n → Fin 2) (f : Fin n → RealTest) : ℝ :=
  ∑ j, RealWord μ l (Function.update f j (generator (f j)))

/-- Replacing a single slot does not enlarge any support. -/
def replace (i : Separate.Test) (j : Fin i.n) : Separate.Test :=
  let g := Function.update i.f j (generator (i.f j))
  have hs (k) : tsupport ⇑(g k) ⊆ tsupport ⇑(i.f k) := by
    by_cases hk : k = j
    · subst k
      simpa only [g, Function.update_self] using generator_tsupport (i.f j)
    · simp only [g, Function.update_of_ne hk, Set.Subset.refl]
  ⟨i.n, i.l, g, fun k => (i.compact k).of_isClosed_subset (isClosed_tsupport _) (hs k),
    fun a b hab => (i.separate hab).mono (hs a) (hs b)⟩

theorem variation_read (i : Separate.Test) (μ : FieldLaw 2) :
    variation μ i.l i.f = ∑ j, Separate.read (replace i j) μ := rfl

/-- The standard deviation is varied once per magnetic leg. -/
def response (i : Separate.Test) (p : RealTest) (μ : FieldLaw 2) : ℝ :=
  variation μ i.l i.f - i.n * rate μ p * Separate.read i μ

theorem hasDerivAt_word (hS : IsRawField S) (ht : 0 < probeNorm ν S p (spacing t))
    (l : Fin n → Fin 2) (f : Fin n → RealTest) :
    let Y := fun s => law ν S (probeUnit ν S p) (spacing s)
    HasDerivAt (fun s => RealWord (Y s) l f)
      (variation (Y t) l f - n * rate (Y t) p * RealWord (Y t) l f) t := by
  dsimp only
  simp only [variation, word_law ν hS]
  refine ((hasDerivAt_unit_pow hS ht n).fun_mul (hasDerivAt_rawWord ν hS l f t)).congr_deriv ?_
  rw [← Finset.mul_sum]
  ring

theorem hasDerivAt_read (hS : IsRawField S) (ht : 0 < probeNorm ν S p (spacing t))
    (i : Separate.Test) :
    HasDerivAt (fun s => Separate.read i (law ν S (probeUnit ν S p) (spacing s)))
      (response i p (law ν S (probeUnit ν S p) (spacing t))) t :=
  hasDerivAt_word hS ht i.l i.f

theorem eventually_hasDerivAt (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) :
    ∀ᶠ t in atTop, ∀ i : Separate.Test,
      HasDerivAt (fun s => Separate.read i (law ν S (probeUnit ν S p) (spacing s)))
        (response i p (law ν S (probeUnit ν S p) (spacing t))) t :=
  (eventually_pos hν hS hp).mono fun _ ht => hasDerivAt_read hS ht

/-- Pull back a log-time derivative along an arbitrary differentiable
positive real spacing. -/
theorem hasDerivAt_path {F : Spacing → ℝ} {a : ℝ → Spacing} {v d : ℝ}
    (ha : HasDerivAt (fun s => (a s).val) v t)
    (hF : HasDerivAt (fun s => F (spacing s)) d (-Real.log (a t).val)) :
    HasDerivAt (fun s => F (a s)) (d * (-(v / (a t).val))) t := by
  simpa only [Function.comp_def, Pi.neg_apply, Speed.spacing_neg_log] using
    hF.comp t (ha.log (a t).property.ne').neg

theorem hasDerivAt_read_path (hS : IsRawField S) {a : ℝ → Spacing} {v : ℝ}
    (ha : HasDerivAt (fun s => (a s).val) v t) (ht : 0 < probeNorm ν S p (a t))
    (i : Separate.Test) :
    HasDerivAt (fun s => Separate.read i (law ν S (probeUnit ν S p) (a s)))
      (response i p (law ν S (probeUnit ν S p) (a t)) * (-(v / (a t).val))) t := by
  refine hasDerivAt_path (F := fun b => Separate.read i (law ν S (probeUnit ν S p) b)) ha ?_
  have hh : 0 < probeNorm ν S p (spacing (-Real.log (a t).val)) := by
    rwa [Speed.spacing_neg_log]
  simpa only [Speed.spacing_neg_log] using hasDerivAt_read hS hh i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation
end
