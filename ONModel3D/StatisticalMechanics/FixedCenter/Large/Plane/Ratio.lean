module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Local
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Ring

/-! Imaginary rotations of finitely many orthogonal planes, each with its own
table. The ratio of the partition functions is the mean of a product of
conditional ratios, and its logarithm is at least half of the sum of the
curvatures, continuity/density-energy.md, lines 122–140 and
continuity/smooth-charge.md, lines 114–122. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane

open MeasureTheory LeeYang PhaseDiagram

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N}
  {u v : E → I} {J : E → ℝ} {U : (I → Spin N) → ℝ}

/-- Pairwise orthogonal planes, given by pairs of distinct axes. -/
structure Family (N : ℕ+) (L : Type) where
  first : L → Fin N
  second : L → Fin N
  ne : ∀ l, first l ≠ second l
  separate : ∀ l m, l ≠ m → first l ≠ first m ∧ first l ≠ second m ∧
    second l ≠ first m ∧ second l ≠ second m

/-- A potential which only reads coordinates outside all planes of a family. -/
def Outside {L : Type} (P : Family N L) (U : (I → Spin N) → ℝ) : Prop :=
  ∀ l, Visible (P.ne l) U

theorem energy_zero_field (a b : Fin N) (σ : I → Spin N) :
    energy a u v J 0 U σ = energy b u v J 0 U σ := by
  simp [energy, projection]

variable {L : Type} (P : Family N L)

omit [Fintype I] in
theorem twist_other {l m : L} (hlm : l ≠ m) (t : E → ℝ) (σ : I → Spin N) (x : I → Circle) :
    twist u v J (P.first m) (P.second m) t (place (P.ne l) σ x) =
      twist u v J (P.first m) (P.second m) t σ := by
  obtain ⟨h1,h2,h3,h4⟩ := P.separate l m hlm
  have hf (i : I) := place_other (P.ne l) σ x i (P.first m) h1.symm h3.symm
  have hs (i : I) := place_other (P.ne l) σ x i (P.second m) h2.symm h4.symm
  simp only [twist, contact, wedge, hf, hs]

omit [Fintype I] in
theorem radius_other {l m : L} (hlm : l ≠ m) (σ : I → Spin N) (x : I → Circle) (i : I) :
    radius (P.first m) (P.second m) (place (P.ne l) σ x i) =
      radius (P.first m) (P.second m) (σ i) := by
  obtain ⟨h1,h2,h3,h4⟩ := P.separate l m hlm
  have hr := radius_sq (P.ne m)
  refine (sq_eq_sq₀ (radius_nonneg _) (radius_nonneg _)).mp ?_
  rw [hr, hr, place_other (P.ne l) σ x i (P.first m) h1.symm h3.symm,
    place_other (P.ne l) σ x i (P.second m) h2.symm h4.symm]

/-- The product of the conditional ratios of the planes in a finite set. -/
def product (u v : E → I) (J : E → ℝ) (t : L → E → ℝ) (S : Finset L) (σ : I → Spin N) : ℝ :=
  ∏ l ∈ S, localRatio (P.first l) (P.second l) u v J 0 (t l) σ

theorem continuous_product (t : L → E → ℝ) (S : Finset L) :
    Continuous (product (I := I) P u v J t S) :=
  continuous_finsetProd _ fun l _ => continuous_localRatio (t l)

/-- The twisted integral over a finite set of planes. -/
theorem integral_planes [DecidableEq L] (hJ : ∀ e, 0 ≤ J e) (hU : Outside P U) (hc : Continuous U)
    (t : L → E → ℝ) (c : Fin N) (S : Finset L) :
    ∀ T : Finset L, Disjoint S T →
      (∫ σ, Complex.exp (∑ l ∈ S, twist u v J (P.first l) (P.second l) (t l) σ) *
        (product P u v J t T σ : ℂ) * (Real.exp (energy c u v J 0 U σ) : ℂ) ∂prior I N) =
      ∫ σ, (product P u v J t (S ∪ T) σ : ℂ) *
        (Real.exp (energy c u v J 0 U σ) : ℂ) ∂prior I N := by
  induction S using Finset.induction_on with
  | empty =>
    intro T _
    simp
  | @insert l S hl ih =>
    intro T hT
    have hlT : l ∉ T := fun h => Finset.disjoint_left.mp hT (Finset.mem_insert_self l S) h
    have hST : Disjoint S (insert l T) := by
      rw [Finset.disjoint_insert_right]
      exact ⟨hl,Finset.disjoint_of_subset_left (Finset.subset_insert _ _) hT⟩
    let F (σ : I → Spin N) : ℂ := Complex.exp (∑ m ∈ S, twist u v J (P.first m) (P.second m) (t m) σ) *
      (product P u v J t T σ : ℂ)
    have hF : Continuous F := (continuous_finsetSum _ fun m _ => continuous_twist (t m)).cexp.mul
      (Complex.continuous_ofReal.comp (continuous_product P t T))
    have hv (σ x) : F (place (P.ne l) σ x) = F σ := by
      have h1 : (∑ m ∈ S, twist u v J (P.first m) (P.second m) (t m) (place (P.ne l) σ x)) =
          ∑ m ∈ S, twist u v J (P.first m) (P.second m) (t m) σ :=
        Finset.sum_congr rfl fun m hm =>
          twist_other P (fun h : l = m => hl (h.symm ▸ hm)) (t m) σ x
      have h2 : product P u v J t T (place (P.ne l) σ x) = product P u v J t T σ :=
        Finset.prod_congr rfl fun m hm => localRatio_congr (t m) fun i =>
          radius_other P (fun h : l = m => hlT (h.symm ▸ hm)) σ x i
      simp only [F, h1, h2]
    have hi := integral_twist (u := u) (v := v) (P.ne l) hJ (h := 0) (fun _ => le_rfl) (hU l) hc (t l) hF hv
    simp only [energy_zero_field (P.first l) c] at hi
    have hq := ih (insert l T) hST
    rw [Finset.union_insert, ← Finset.insert_union] at hq
    rw [← hq]
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun σ => ?_)) (hi.trans
      (integral_congr_ae (ae_of_all _ fun σ => ?_)))
    · dsimp only [F]
      rw [Finset.sum_insert hl, Complex.exp_add]
      ring
    · dsimp only [F]
      rw [product, product, Finset.prod_insert hlT, Complex.ofReal_mul]
      ring

variable [Fintype L]

/-- The ratio of the partition functions for all planes. -/
def familyRatio (u v : E → I) (J : E → ℝ) (H : (I → Spin N) → ℝ) (t : L → E → ℝ) : ℝ :=
  (∫ σ, Complex.exp (∑ l, twist u v J (P.first l) (P.second l) (t l) σ) *
    (Real.exp (H σ) : ℂ) ∂prior I N).re / partition H

theorem familyRatio_eq (hJ : ∀ e, 0 ≤ J e) (hU : Outside P U) (hc : Continuous U)
    (t : L → E → ℝ) (c : Fin N) :
    familyRatio P u v J (energy c u v J 0 U) t =
      mean (energy c u v J 0 U) (product P u v J t Finset.univ) := by
  classical
  have h := integral_planes (u := u) (v := v) P hJ hU hc t c Finset.univ ∅
    (Finset.disjoint_empty_right _)
  simp only [product, Finset.prod_empty, Complex.ofReal_one, mul_one, Finset.union_empty] at h
  rw [familyRatio, h, mean]
  refine congrArg (· / partition _) ?_
  have hr : (∫ σ, ((∏ l, localRatio (P.first l) (P.second l) u v J 0 (t l) σ : ℝ) : ℂ) *
      (Real.exp (energy c u v J 0 U σ) : ℂ) ∂prior I N) =
        ((∫ σ, (∏ l, localRatio (P.first l) (P.second l) u v J 0 (t l) σ) *
          Real.exp (energy c u v J 0 U σ) ∂prior I N : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (ae_of_all _ fun σ => (Complex.ofReal_mul _ _).symm)
  rw [hr, Complex.ofReal_re]
  rfl

omit [Fintype L] in
theorem one_le_product (hJ : ∀ e, 0 ≤ J e) (t : L → E → ℝ) (S : Finset L) (σ : I → Spin N) :
    1 ≤ product P u v J t S σ :=
  Finset.one_le_prod₀ fun l _ => one_le_localRatio hJ (fun _ => le_rfl) (t l) σ

/-- Imaginary rotations increase the partition function. -/
theorem one_le_familyRatio (hJ : ∀ e, 0 ≤ J e) (hU : Outside P U) (hc : Continuous U)
    (t : L → E → ℝ) (c : Fin N) : 1 ≤ familyRatio P u v J (energy c u v J 0 U) t := by
  rw [familyRatio_eq P hJ hU hc]
  have hH := continuous_energy (a := c) (u := u) (v := v) (J := J) (h := 0) hc
  exact (LayerBridge.Capacity.mean_const hH 1).symm.trans_le
    (LayerBridge.Capacity.mean_mono hH continuous_const (continuous_product P t _)
      (one_le_product P hJ t _))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane
end
