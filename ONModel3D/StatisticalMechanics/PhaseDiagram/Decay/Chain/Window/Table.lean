module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Window.Response
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Window.Riemann

/-! The remaining windows are integrated on a product of corner cells.
Their disjoint supports ensure a common bound, and coincidences of any two
heights form a null set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Selector
open Selector.Circle (skew skew_bounds look)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n R L : ℕ} {φ : Space → ℝ} {w : Fin n → Space → ℝ} {p : Fin n → Space}
  {F : ℕ → (Fin n → Site) → ℝ}

open Metric Set
open Duration (tables)

theorem separated_ae (n : ℕ) (a : Fin 3) :
    ∀ᵐ p : Fin n → Space, ∀ k l, k ≠ l → p k a ≠ p l a := by
  refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun l => ?_
  by_cases hkl : k = l
  · exact .of_forall fun _ h => (h hkl).elim
  let P : (Fin n → Space) →ₗ[ℝ] ℝ :=
    { toFun := fun p => p k a - p l a
      map_add' := fun p q => by simp only [Pi.add_apply,PiLp.add_apply]; ring
      map_smul' := fun c p => by simp [mul_sub] }
  have h : LinearMap.ker P ≠ ⊤ := by
    intro he
    let p : Fin n → Space := Pi.single k (EuclideanSpace.single a 1)
    have hp : p ∈ LinearMap.ker P := he ▸ Submodule.mem_top
    have h1 := LinearMap.mem_ker.mp hp
    change p k a - p l a = 0 at h1
    simp [p,Pi.single_eq_of_ne (Ne.symm hkl)] at h1
  refine measure_mono_null (fun p hp => ?_) (Measure.addHaar_submodule volume _ h)
  exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (by_contra fun hne => hp fun _ => hne))

def productWeight (w : Fin n → Space → ℝ) (R : ℕ) (x : Fin n → Site) :=
  ∏ k, w k (point R (x k))

def weights (w : Fin n → Space → ℝ) (R : ℕ) (x : Fin n → Site) :=
  ∏ k, w k (point R (x k)) / (R:ℝ)^3

def average (L R : ℕ) (w : Fin n → Space → ℝ) (F : (Fin n → Site) → ℝ) :=
  ∑ x ∈ tables L R (Fin n), weights w R x * F x

def cellValue (L R : ℕ) (w : Fin n → Space → ℝ) (F : (Fin n → Site) → ℝ)
    (p : Fin n → Space) :=
  if corners R p ∈ tables L R (Fin n) then productWeight w R (corners R p) * F (corners R p)
  else 0

theorem average_eq (hR : 1 ≤ R) (L : ℕ) (w : Fin n → Space → ℝ) (F : (Fin n → Site) → ℝ) :
    average L R w F = ∫ p, cellValue L R w F p := by
  have ht := Duration.integral_corners hR (tables L R (Fin n)) (fun x => productWeight w R x * F x)
  refine Eq.trans ?_ ht.symm
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [weights,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    productWeight,div_pow,one_pow]
  ring

theorem productWeight_support {x : Fin n → Site} (h : productWeight w R x ≠ 0) :
    OnSites w R x := by
  intro k
  exact subset_closure (show w k (point R (x k)) ≠ 0 from
    fun e => h (Finset.prod_eq_zero (Finset.mem_univ k) e))

theorem productWeight_bound (hw : ∀ k, Window L (w k)) :
    ∃ K : ℝ, 0 < K ∧ ∀ (R : ℕ) (x : Fin n → Site), |productWeight w R x| ≤ K := by
  choose K hK h1 using fun k => (hw k).bound
  refine ⟨∏ k, K k,Finset.prod_pos fun _ _ => hK _,fun R x => ?_⟩
  rw [productWeight,Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k _ => h1 k _

theorem cell_measurable (L R : ℕ) (w : Fin n → Space → ℝ) (F : (Fin n → Site) → ℝ) :
    Measurable (cellValue L R w F) := by
  classical
  exact (measurable_of_countable fun x => if x ∈ tables L R (Fin n) then productWeight w R x * F x
    else 0).comp (Duration.measurable_corners R n)


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
