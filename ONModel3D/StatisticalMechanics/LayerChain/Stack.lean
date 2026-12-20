module

public import ONModel3D.StatisticalMechanics.LayerChain.Pair
public import ONModel3D.StatisticalMechanics.Specification

/-! Parallel finite windows of the stationary Gibbs law and the independent
reference law in center-plane/short.md, lines 7–14. A chain will use only
finitely many of these translates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerChain

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {μ ρ : ProbabilityMeasure (SpinConfiguration N)}

theorem integral_zero_update (hg : IsGibbsState 0 ρ) (B : Finset Site) (a : Site)
    (F : C(SpinConfiguration N,ℝ)) :
    (∫ σ, F σ ∂ρ.toMeasure) = ∫ σ, ∫ x,
      F (fillRegion (move a B) σ (movePattern N a B x)) ∂reference N B ∂ρ.toMeasure := by
  rw [integral_update_of_gibbs hg (move a B)
    (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
  apply integral_congr_ae
  filter_upwards with σ
  rw [integral_updateLaw]
  simp only [resample,finiteExpectation,weight,zero_mul,Real.exp_zero,mul_one,
    integral_const,probReal_univ,one_smul,div_one]
  exact (integral_movePattern a B (fun η => F (fillRegion (move a B) σ η))).symm

theorem shiftRead_fill (B : Finset Site) (a : Site) (σ : SpinConfiguration N) (x : Pattern N B) :
    shiftRead B a (fillRegion (move a B) σ (movePattern N a B x)) = x := by
  have h (τ : SpinConfiguration N) : shiftRead B a τ = shiftRead B 0 (shift a τ) := by
    rw [shiftRead_shift, zero_add]
  rw [h,shift_fill,shiftRead_zero]
  funext i
  simp [fillRegion]

structure Stack (N : ℕ+) where
  k : Fin 3
  bottom : ℤ
  B : Finset Site
  flat : ∀ x ∈ B, x k = 0
  β : ℝ
  μ : ProbabilityMeasure (SpinConfiguration N)
  stationary : IsTranslationInvariant μ
  gibbs : IsGibbsState β μ
  ρ : ProbabilityMeasure (SpinConfiguration N)
  zero : IsGibbsState 0 ρ

namespace Stack

variable {N : ℕ+} (D : Stack N)

abbrev Row := Pattern N D.B

def offset (i : ℕ) : Site := Pi.single D.k (D.bottom + i)

def row (i : ℕ) (σ : SpinConfiguration N) : D.Row := shiftRead D.B (D.offset i) σ

def replace (i : ℕ) (σ : SpinConfiguration N) (x : D.Row) :=
  fillRegion (move (D.offset i) D.B) σ (movePattern N (D.offset i) D.B x)

theorem offset_succ (i : ℕ) : D.offset (i+1) = D.offset i + Pi.single D.k 1 := by
  funext t
  by_cases h : t = D.k
  · simp [offset,h,add_assoc]
  · simp [offset,h]

theorem height (i : ℕ) (x : ↥D.B) : (x.val + D.offset i) D.k = D.bottom + i := by
  simp only [Pi.add_apply, D.flat x.val x.property, zero_add, offset, Pi.single_eq_same]

theorem disjoint : Disjoint D.B (D.B.image (fun x => x + (Pi.single D.k 1 : Site))) := by
  refine Finset.disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
  have h := D.flat _ hx
  simp [D.flat z hz] at h

theorem continuous_row (i : ℕ) : Continuous (D.row i) :=
  continuous_shiftRead _ _

theorem row_replace_self (i : ℕ) (σ : SpinConfiguration N) (x : D.Row) :
    D.row i (D.replace i σ x) = x := shiftRead_fill _ _ _ _

theorem row_replace {i j : ℕ} (h : i ≠ j) (σ : SpinConfiguration N) (x : D.Row) :
    D.row i (D.replace j σ x) = D.row i σ := by
  funext y
  have hn : y.val + D.offset i ∉ move (D.offset j) D.B := by
    intro hm
    obtain ⟨z,hz,he⟩ := Finset.mem_map.mp hm
    change D.offset j + z = y.val + D.offset i at he
    have hj := D.height j ⟨z,hz⟩
    rw [add_comm,he,D.height] at hj
    exact h (by omega)
  exact dite_eq_right hn

theorem integral_replace (i : ℕ) (F : C(SpinConfiguration N,ℝ)) :
    (∫ σ, F σ ∂D.ρ.toMeasure) = ∫ σ, ∫ x,
      F (D.replace i σ x) ∂reference N D.B ∂D.ρ.toMeasure :=
  integral_zero_update D.zero _ _ F

end Stack

end QFTModel.ONModel3D.StatisticalMechanics.LayerChain
end
