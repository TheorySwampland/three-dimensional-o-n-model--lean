module

public import UniqueCFT.Analysis.Rigidity.Arc.Quotient
public import UniqueCFT.Analysis.Rigidity.Arc.RealForm

/-! The common quotient detected by the stationary jet maps at a fixed
cutoff. Positive coefficients of the target jets may be complex. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Separated

open MvPowerSeries
open UniqueCFT.Rigidity.Arc (QuotientRing RealJet)

variable {ι : Type} (F : ι → MvPowerSeries ι ℝ) (M : ℕ)

def kernel : Ideal (QuotientRing ι F M) :=
  ⨅ n : Fin (M + 1), ⨅ ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n,
    RingHom.ker ψ.toRingHom

abbrev Quotient := QuotientRing ι F M ⧸ kernel F M

def project : QuotientRing ι F M →ₐ[ℝ] Quotient F M :=
  Ideal.Quotient.mkₐ ℝ (kernel F M)

theorem project_surjective : Function.Surjective (project F M) :=
  Ideal.Quotient.mk_surjective

variable {F M} {n : ℕ}

def evaluate (hn : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n) :
    Quotient F M →ₐ[ℝ] RealJet n :=
  Ideal.Quotient.liftₐ _ ψ fun _ hx =>
    (Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hx ⟨n, Nat.lt_succ_of_le hn⟩)) ψ

@[simp] theorem evaluate_project (hn : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n)
    (x : QuotientRing ι F M) : evaluate hn ψ (project F M x) = ψ x := rfl

theorem ext {x y : Quotient F M}
    (h : ∀ n (hn : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n),
      evaluate hn ψ x = evaluate hn ψ y) : x = y := by
  obtain ⟨x, rfl⟩ := project_surjective F M x
  obtain ⟨y, rfl⟩ := project_surjective F M y
  rw [← sub_eq_zero, ← map_sub]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  refine Ideal.mem_iInf.mpr fun n => Ideal.mem_iInf.mpr fun ψ => ?_
  change ψ (x - y) = 0
  rw [map_sub, sub_eq_zero]
  simpa only [evaluate_project] using h n (Nat.le_of_lt_succ n.isLt) ψ

def residue (hz : ∀ i, constantCoeff (F i) = 0) : Quotient F M →ₐ[ℝ] ℝ :=
  (RealJet.residue 0).comp (evaluate (Nat.zero_le M)
    ((Algebra.ofId ℝ (RealJet 0)).comp (QuotientRing.residue F M hz)))

@[simp] theorem residue_project (hz : ∀ i, constantCoeff (F i) = 0)
    (x : QuotientRing ι F M) :
    residue hz (project F M x) = QuotientRing.residue F M hz x := by
  simp only [residue, AlgHom.comp_apply, evaluate_project, Algebra.ofId_apply, AlgHom.commutes,
    Algebra.algebraMap_self_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Separated
end
