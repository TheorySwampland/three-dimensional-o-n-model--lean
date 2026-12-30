module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Spike.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Exterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The sum of the readings in a block of cells is a reading of the spins
near the boundary of the block, up to an error with bounded moments. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open MeasureTheory Finset StatisticalMechanics NonGaussian
open Chain.Scale.Report.Gain.Carrier (reading shell tame_shell shell_depends Tame cells node)
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {m L k : ℕ}

/-- Position of a cell of width 2m+1. -/
@[expose] def cellAt (m : ℕ) (u : Site) : Site := node (2*m+1) 0 u

theorem cellAt_apply (m : ℕ) (u : Site) (j : Fin 3) : cellAt m u j = (2*m+1)*u j := by
  simp [cellAt,node]

theorem cellAt_add (m : ℕ) (u v : Site) : cellAt m (u+v) = cellAt m u + cellAt m v := by
  funext j
  rw [Pi.add_apply,cellAt_apply,cellAt_apply,cellAt_apply,Pi.add_apply,mul_add]

/-- Reading of one cell. -/
@[expose] noncomputable def item (ν : ProbabilityMeasure Ω) (m : ℕ) (u : Site) (σ : Ω) : ℝ :=
  level ν m (StatisticalMechanics.shift (cellAt m u) σ)

theorem shift_shift (a b : Site) (σ : Ω) : StatisticalMechanics.shift a (StatisticalMechanics.shift b σ) = StatisticalMechanics.shift (b+a) σ :=
  funext fun x => congrArg σ (add_assoc b a x).symm

theorem item_shift (ν : ProbabilityMeasure Ω) (m : ℕ) (u v : Site) (σ : Ω) :
    item ν m u (StatisticalMechanics.shift (cellAt m v) σ) = item ν m (v+u) σ := by
  rw [item,item,shift_shift,cellAt_add]

/-- Sum over the cells at distance at most L. -/
@[expose] noncomputable def near (ν : ProbabilityMeasure Ω) (m L : ℕ) (σ : Ω) : ℝ := ∑ u ∈ box L, item ν m u σ

theorem Local.mono {r R : ℕ} {X : Ω → ℝ} (h : Local r X) (hr : r ≤ R) : Local R X :=
  ⟨h.bounded,h.reads.mono (by exact_mod_cast Critical.Cut.box_subset hr)⟩

theorem item_local (ν : ProbabilityMeasure Ω) (m : ℕ) {u : Site} (hu : u ∈ box L) : Local ((L+5)*(2*m+1)) (item ν m u) := by
  have h := level_local ν m
  refine ⟨⟨h.bounded.1.comp (continuous_shift _).measurable,h.bounded.2.imp fun K h σ => h _⟩,fun σ τ he => h.reads fun x hx => he _ ?_⟩
  have h₁ := mem_box_iff.mp (mem_coe.mp hx)
  have h₂ := mem_box_iff.mp hu
  refine mem_coe.mpr (mem_box_iff.mpr fun j => ?_)
  have h₃ := h₁ j
  have h₄ := h₂ j
  have hs : (0:ℤ) ≤ 2*m+1 := by positivity
  have h₅ := mul_le_mul_of_nonneg_left h₄.1 hs
  have h₆ := mul_le_mul_of_nonneg_left h₄.2 hs
  rw [Pi.add_apply,cellAt_apply]
  push_cast at h₃ ⊢
  constructor <;> nlinarith only [h₃.1,h₃.2,h₅,h₆]

theorem Local.sum {I : Type*} (S : Finset I) {r : ℕ} {F : I → Ω → ℝ} (h : ∀ i ∈ S, Local r (F i)) : Local r fun σ => ∑ i ∈ S, F i σ := by
  classical
  choose! K hK using fun i hi => (h i hi).bounded.2
  refine ⟨⟨Finset.measurable_fun_sum S fun i hi => (h i hi).bounded.1,∑ i ∈ S, K i,fun σ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => hK i hi σ)⟩,fun σ τ he => sum_congr rfl fun i hi => (h i hi).reads he⟩

theorem near_local (ν : ProbabilityMeasure Ω) (m L : ℕ) : Local ((L+5)*(2*m+1)) (near ν m L) :=
  Local.sum _ fun _ hu => item_local ν m hu

/-- A reading outside the inner part of the block, and an error. -/
theorem exterior_form (hν : IsFreeBoundaryState betaChi ν) {l : ℕ} (hl : 5 ≤ l) : ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧ ∀ m : ℕ, 1 ≤ m →
    ∃ U E : Ω → ℝ, (∀ σ, near ν m l σ = U σ + E σ) ∧ Measurable U ∧ DependsOn U (box ((l-5)*(2*m+1)) : Set Site)ᶜ ∧
      Tame ν.toMeasure C E := by
  obtain ⟨C,hC,h⟩ := tame_shell hν (2*l+2)
  refine ⟨C,hC,fun m hm => ?_⟩
  let a : Site := fun _ => -(l:ℤ)
  let b : Site := fun _ => l
  let c := ∫ τ, reading m τ ∂ν.toMeasure
  have ht := h m a b hm fun j => ⟨by change -(l:ℤ) ≤ l; omega,by change (l:ℤ)-(-(l:ℤ))+2 ≤ (2*l+2 : ℕ); push_cast; omega⟩
  let E : Ω → ℝ := fun σ => ∑ u ∈ cells a b, reading m (StatisticalMechanics.shift (node (2*m+1) 0 u) σ) - shell m a b σ
  have hb : cells a b = box l := rfl
  have he (σ : Ω) : near ν m l σ = (shell m a b σ - (box l).card*c) + E σ := by
    change ∑ u ∈ box l, (reading m (StatisticalMechanics.shift (cellAt m u) σ) - c) = _
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    change _ = (shell m a b σ - (box l).card*c) + (∑ u ∈ box l, reading m (StatisticalMechanics.shift (cellAt m u) σ) - shell m a b σ)
    ring
  refine ⟨fun σ => shell m a b σ - (box l).card*c,E,he,?_,?_,ht⟩
  · have hf : (fun σ => shell m a b σ - (box l).card*c) = fun σ => near ν m l σ - E σ := funext fun σ => by rw [he]; ring
    rw [hf]
    exact (near_local ν m l).bounded.1.sub ht.measurable
  · intro σ τ hσ
    refine congrArg (· - _) (shell_depends m a b fun x hx => hσ x fun hx' => ?_)
    obtain ⟨j,hj⟩ := hx
    have h₁ := mem_box_iff.mp (mem_coe.mp hx') j
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [Nat.add_sub_cancel_left] at h₁
    have hs : (0:ℤ) ≤ n*(2*m+1) := by positivity
    push_cast at h₁
    rcases hj with hj | hj
    · have := (abs_le.mp hj).2
      simp only [a] at this
      push_cast at this
      nlinarith only [this,h₁.1,hs]
    · have := (abs_le.mp hj).1
      simp only [b] at this
      push_cast at this
      nlinarith only [this,h₁.2,hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
