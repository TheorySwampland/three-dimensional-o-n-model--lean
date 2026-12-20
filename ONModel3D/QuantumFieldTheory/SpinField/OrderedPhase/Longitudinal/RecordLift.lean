module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.RecordWeight

/-! Embed a fixed observation window in a finite torus. Coefficients
vanish outside the image, where the record is unobserved. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open Critical.Charge

variable {I T : Type} {N : ℕ+}

def extendCoeffs (ι : I ↪ T) (b : I → ℝ) : T → ℝ :=
  Function.extend ι b 0

def extendRecord (ι : I ↪ T) (ω : I → Sparse.Record) : T → Sparse.Record :=
  Function.extend ι ω (fun _ => none)

theorem extendCoeffs_apply (ι : I ↪ T) (b : I → ℝ) (a : I) :
    extendCoeffs ι b (ι a) = b a :=
  ι.injective.extend_apply b 0 a

theorem extendCoeffs_of_notMem (ι : I ↪ T) (b : I → ℝ) {t : T} (ht : t ∉ Set.range ι) :
    extendCoeffs ι b t = 0 :=
  Function.extend_apply' (f := ι) b (0 : T → ℝ) t ht

theorem extendRecord_apply (ι : I ↪ T) (ω : I → Sparse.Record) (a : I) :
    extendRecord ι ω (ι a) = ω a :=
  ι.injective.extend_apply ω (fun _ => none) a

theorem extendRecord_of_notMem (ι : I ↪ T) (ω : I → Sparse.Record)
    {t : T} (ht : t ∉ Set.range ι) : extendRecord ι ω t = none :=
  Function.extend_apply' (f := ι) ω (fun _ => none) t ht

variable [Fintype I] [Fintype T]

theorem axisSum_extendCoeffs (ι : I ↪ T) (b : I → ℝ) (z : Fin N) (η : T → Spin N) :
    axisSum z (extendCoeffs ι b) η = ∑ a, b a * (η (ι a)).val z := by
  rw [axisSum]
  symm
  refine Fintype.sum_of_injective ι ι.injective _ _ ?_ ?_
  · intro t ht
    rw [extendCoeffs_of_notMem ι b ht, zero_mul]
  · intro a
    rw [extendCoeffs_apply]

theorem prod_extendRecord (ι : I ↪ T) (ω : I → Sparse.Record) (f : T → Sparse.Record → ℝ)
    (c : ℝ) (hf : ∀ t, f t none = c) :
    (∏ t, f t (extendRecord ι ω t)) =
      c ^ (Fintype.card T - Fintype.card I) * ∏ a, f (ι a) (ω a) := by
  classical
  have hs := Finset.subset_univ (Finset.univ.map ι)
  rw [← Finset.prod_sdiff hs, Finset.prod_map]
  have he (t : T) (ht : t ∈ Finset.univ \ Finset.univ.map ι) :
      f t (extendRecord ι ω t) = c := by
    have hn : t ∉ Set.range ι := by
      rintro ⟨a, rfl⟩
      exact (Finset.mem_sdiff.mp ht).2 (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩)
    rw [extendRecord_of_notMem ι ω hn, hf]
  rw [Finset.prod_congr rfl he, Finset.prod_const, Finset.card_sdiff_of_subset hs,
    Finset.card_map, Finset.card_univ, Finset.card_univ]
  simp only [extendRecord_apply]

theorem recordWeight_extendRecord (ι : I ↪ T) (ω : I → Sparse.Record) (p : ℝ) (P : T → ℝ) :
    Sparse.recordWeight p P (extendRecord ι ω) =
      (1 - p) ^ (Fintype.card T - Fintype.card I) * Sparse.recordWeight p (P ∘ ι) ω :=
  prod_extendRecord ι ω (fun t => Sparse.weight p (P t)) (1 - p) (fun _ => rfl)

theorem recordRate_extendRecord (ι : I ↪ T) (ω : I → Sparse.Record) (p : ℝ) :
    recordRate p (extendRecord ι ω) =
      (1 - p) ^ (Fintype.card T - Fintype.card I) * recordRate p ω :=
  prod_extendRecord ι ω (fun _ r => if r = none then 1 - p else p) (1 - p) (fun _ => rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
