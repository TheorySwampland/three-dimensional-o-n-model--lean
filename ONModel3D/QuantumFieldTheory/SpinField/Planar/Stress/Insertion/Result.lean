module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Unique
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.CFT
open Filter MeasureTheory
open scoped Topology ContDiff

/-! The radial finite-word inequality upgrades ordinary point splitting to
uniform compact bounds. Only the signed collision tail remains as a contact
estimate. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {μ : FieldLaw 2} {K : Kernel 2} {Δ B : ℝ}

open Insertion.Radial

/-- Real Euclidean reflection positivity and conformal covariance give
the compact bound without assuming a rate in the point-splitting limit. -/
theorem HasPointSplitting.bound (hs : HasPointSplitting G Δ B)
    (hc : G.IsConformal (fun _ => Δ)) : HasSplitBound G Δ B := by
  intro n l L hL hsep A ha
  obtain ⟨r, hr, hd⟩ := chart_size hL hsep
  obtain ⟨C, hC⟩ := compact_majorant hc hL hr hsep hd l
  obtain ⟨M, hM⟩ := profile_bound hs hr ha
  refine ⟨‖r⁻¹ ^ (-(n : ℝ) * Δ - 3)‖ * Real.sqrt (M * C), ?_⟩
  filter_upwards [self_mem_nhdsWithin, narrow_width hr, hM] with h hh hsmall hm p hp
  have hi := (Fin.cons_injective_iff.mp (hsep p hp)).2
  rw [normalized_split hc hr hh hsmall A B l p hi (hd p hp), norm_mul]
  refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (norm_nonneg _)
  rw [Real.norm_eq_abs, sq_abs]
  refine (split_sq_le hc (mul_pos hr hh) hsmall A B l (magnify_injective hr hi)
    (hd p hp)).trans ?_
  refine (le_abs_self _).trans ?_
  rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
  exact mul_le_mul hm (hC p hp) (norm_nonneg _) ((norm_nonneg _).trans hm)

/-- All compact windows, including those touching the stress center, share
one insertion computed from the original magnetization kernel. -/
theorem HasSplitTail.magneticInsertion (ht : HasSplitTail G Δ B)
    (hm : RepresentsCompactMoments μ K) (hk : Conformal K Δ)
    (hG : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (hc : G.IsConformal (fun _ => Δ)) (hs : HasPointSplitting G Δ B) :
    IsStressInsertion G Δ B (magneticInsertion K Δ B) := by
  rw [← splitInsertion_eq_magnetic hG]
  exact ht.insertion hm hk hG hs (hs.bound hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
