module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure.Symmetry
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Statement
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Pendant

/-! The elementary comparisons of moderate.md, section 1, which the pressure estimate
uses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure

open LeeYang PhaseDiagram

variable {N : ℕ+}

/-- The elementary comparisons at a positive field, for the outer axis `c`. -/
structure Elementary (β : ℝ) (a b c : Fin N) : Prop where
  variance : ∀ (k : ℕ) (s h : ℝ), 0 ≤ s → 0 < h →
    covariance (dyadicAction β a b k s h) (field a) (field a) ≤
      Fintype.card (DyadicTorus k) * level β a b k s h / h
  lower : ∀ (k : ℕ) (s h : ℝ), 0 ≤ s → 0 < h → level β a b k s h ^ 4 ≤
    mean (dyadicAction β a b k s h) fun σ => (σ (.inr 0)).val a ^ 2 - (σ (.inr 0)).val b ^ 2
  upper : ∀ (k : ℕ) (s h : ℝ), 0 ≤ s → 0 < h →
    mean (dyadicAction β a b k s h) (fun σ => (σ (.inr 0)).val a ^ 2 - (σ (.inr 0)).val b ^ 2) ≤
      level β a b k s h ^ 2
  hidden : ∀ (k : ℕ) (s h : ℝ), 0 ≤ s → 0 < h →
    mean (dyadicAction β a b k s h) (fun σ => (σ (.inr 0)).val c ^ 2) ≤
      mean (dyadicAction β a b k s h) fun σ => (σ (.inr 0)).val b ^ 2

variable {β : ℝ} {a b c : Fin N}

theorem elementary (hβ : 0 ≤ β) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    Elementary β a b c where
  variance k _ _ hs hh :=
    Compare.pendant_total_variance_le hab hβ hs (dyadicProjection k) hh hab
  lower k _ _ hs hh := Compare.pendant_pow_four_le hab hβ hs hh.le (dyadicProjection k) _
  upper k _ _ hs hh := Compare.pendant_split_le hab hβ hs hh.le (dyadicProjection k) _
  hidden k _ _ hs hh := Compare.pendant_outer_le hab hβ hs hh.le (dyadicProjection k) hca hcb _

theorem level_nonneg (hβ : 0 ≤ β) (hab : a ≠ b) (k : ℕ) {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) :
    0 ≤ level β a b k s h :=
  Compare.pendant_first_nonneg hab hβ hs hh (dyadicProjection k) _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure
end
