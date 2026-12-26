module

public import ONModel3D.StatisticalMechanics.Cylinder.Singlet.Copies
import Mathlib.Tactic

/-! A one-dimensional band containing the vacuum has no positive-energy singlet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Singlet

open Finset MeasureTheory Filter
open scoped Topology Matrix

variable {N L : ℕ+} {β ρ lead : ℝ} {p : Option Momentum} {a : Occupation}

/-- Remove the vacuum from a rank-one open band. The smaller energy set
may include a closed positive endpoint. -/
theorem no_positive {I J : Set ℝ} (h₀ : 0 ∈ I) (hJI : J ⊆ I) (hp : ∀ E ∈ J, 0 < E)
    (hl : 0 < lead) (f : Wave N L) (hf : f ≠ 0)
    (hr : ∀ g s t, Rotates g s t → f t = f s) (he : IsEigenfunction β lead f)
    (hI : Module.Finite ℂ (singlets β lead N L none I) ∧
      Module.finrank ℂ (singlets β lead N L none I) = 1) :
    singlets β lead N L none J = ⊥ := by
  have hfI : f ∈ singlets β lead N L none I :=
    Submodule.subset_span ⟨hr, (fun _ h => nomatch h), 0, h₀, by simpa using he⟩
  have := hI.1
  have hspan : Submodule.span ℂ {f} = singlets β lead N L none I :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hfI)
      ((finrank_span_singleton hf).trans hI.2.symm)
  have hsub : singlets β lead N L none I ≤ Module.End.eigenspace (Vacuum.B N L β) (lead : ℂ) := by
    rw [← hspan, Submodule.span_singleton_le_iff_mem]
    exact Vacuum.mem_eigenspace.mpr he
  rw [eq_bot_iff, singlets, Submodule.span_le]
  rintro y ⟨hy, hm, E, hE, h⟩
  have hyI : y ∈ singlets β lead N L none I :=
    Submodule.subset_span ⟨hy, hm, E, hJI hE, h⟩
  have hlt : lead * Real.exp (-E) < lead :=
    mul_lt_of_lt_one_right hl (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hp E hE)))
  have hd : ((lead * Real.exp (-E) : ℝ) : ℂ) - lead ≠ 0 :=
    sub_ne_zero.mpr (Complex.ofReal_injective.ne hlt.ne)
  have hz : (((lead * Real.exp (-E) : ℝ) : ℂ) - lead) • y = 0 := by
    rw [sub_smul ((lead * Real.exp (-E) : ℝ) : ℂ) (lead : ℂ) y, ← Vacuum.eigen_iff.mp h,
      ← Vacuum.eigen_iff.mp (Vacuum.mem_eigenspace.mp (hsub hyI)), sub_self]
  exact (Submodule.mem_bot ℂ).mpr ((smul_eq_zero.mp hz).resolve_left hd)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Singlet
end
