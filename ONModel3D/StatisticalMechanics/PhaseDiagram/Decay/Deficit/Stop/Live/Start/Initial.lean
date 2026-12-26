module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Zero.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Opening

/-! The initial error in the low cumulants, before changing the initial
values of the path. This uses precisely the first estimate of CumulantStart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live

open MeasureTheory Matrix Finset Ladder Report
open Schatten (norm)
open scoped Classical

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {R K m : ℕ} {s w c cost σ δ : ℝ}

/-- The low-order part of the start estimate on the full slab. -/
def Initial (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (w cost c σ : ℝ) : Prop :=
  ∀ g : SpinConfiguration N → ℝ, Measurable g → (∀ ω, 0 ≤ g ω ∧ g ω ≤ 1) →
    1 - ∫ ω, g ω ∂ν.toMeasure ≤ cost →
      let S := slab 1 w R
      let Q := scaled i j ν R S
      ∀ (t : ℤ) (u : ℝ), 1/R ≤ u → u ≤ 1 → ∀ r : ℕ, 1 ≤ r → r ≤ 3 → ∀ b : Fin r,
        Tensor.square (Tensor.restrict b (band S t u R) fun x =>
          Tensor.joint (tilted ν.toMeasure g) Q x - zero i j ν R S x) ≤ σ * u^c

theorem initial_size {I : Mark R} {u : ℝ} (hσ : 0 ≤ σ) (hδ : 0 < δ)
    (hδ' : δ ≤ 1) (hc : δ ≤ c) (hu : 0 ≤ u) (hu' : u ≤ 1) (hI : u ≤ 4 * I.size) :
    σ * u^c ≤ 4 * σ * I.size^δ := by
  have h₁ : u^c ≤ u^δ :=
    Real.rpow_le_rpow_of_exponent_ge_of_imp hu hu' hc (fun _ he => by linarith)
  have h₂ := Real.rpow_le_rpow hu hI hδ.le
  have h₃ : (4:ℝ)^δ ≤ 4 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 4 by norm_num) hδ'
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) I.size_pos.le] at h₂
  have h₄ := mul_le_mul_of_nonneg_right h₃ (Real.rpow_nonneg I.size_pos.le δ)
  exact (mul_le_mul_of_nonneg_left (h₁.trans (h₂.trans h₄)) hσ).trans_eq (by ring)

/-- A smaller region and a reindexing of the remaining slots give a
rectangular part of the original square sum. -/
theorem matrix_square {X Y V : Type} [Fintype X] [Fintype Y] [Fintype V] [DecidableEq Y]
    {r : ℕ} (b : Fin r) (M : Matrix X Y ℝ) (A : (Fin r → V) → ℝ) (J : Set V)
    (P : X → Y → Prop) (e : X × Y → Fin r → V) (he : Function.Injective e)
    (hA : ∀ x y, M x y = A (e (x,y))) (hJ : ∀ x y, P x y → e (x,y) b ∈ J) :
    norm 2 (Low.keep P M) ≤ Tensor.square (Tensor.restrict b J A) := by
  rw [← Real.sqrt_sq (Schatten.norm_nonneg 2 (Low.keep P M)),Schatten.norm_two_sq]
  rw [← Fintype.sum_prod_type (fun p : X × Y => Low.keep P M p.1 p.2 ^ 2)]
  refine Real.sqrt_le_sqrt (sum_le_sum_of_injOn e he.injOn (subset_univ _) ?_
    (fun _ _ _ => sq_nonneg _))
  rintro ⟨x,y⟩ _
  by_cases hp : P x y
  · simp [Low.keep,hp,hA,Tensor.restrict,hJ x y hp]
  · simp [Low.keep,hp,sq_nonneg]

/-- A marked slot in the original slab remains marked in the enlarged slab. -/
theorem mem_band {t : ℤ} {u : ℝ} {I : Mark R} (hs : s ≤ 1) (hI : Within (I.label s w) t u R)
    {x : ↥(slab s w R)} (hx : Lift.test (I.label s w) x) :
    (⟨x.val,slab_mono hs le_rfl x.property⟩ : ↥(slab 1 w R)) ∈ band (slab 1 w R) t u R := by
  cases I with
  | none =>
    obtain ⟨rfl,rfl⟩ := hI
    have h := mem_slab.mp x.property
    refine ⟨h.2.1,?_⟩
    simp only [Int.cast_zero,zero_add,one_mul]
    exact_mod_cast (h.1 0).2
  | some I => exact hI hx

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live
end
