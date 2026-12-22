module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Remove.Single
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Remove.Heavy

/-! Remove all charges by strict induction on the total degree. The final price is exponential in the number of ordinary and double labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Remove

open MeasureTheory Dipole Bridge.Arm StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
open Row
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {x y : ι → Site} {V : ι → ι → ℝ} {i j : ι} {U B : ℝ}

variable {p : ι → Label} {s t : Label} {u v : Site} {c d : ℝ}

local notation "u₀" => Label.plus (x i) (y i) (p i)
local notation "F₀" => term ν (word x y p) 1 u₀
variable (h : Uniform ν x y V U B) (hp : Previous ν x y U B p)
    (hi : (p i).Light)
include h hp hi

theorem light_row (j : ι) :
    legSum (Label.minus (x j) (y j) (p j)) F₀ ≤
      ((if i = j then 1/4 else 0) + (1/4)*V i j) * cost U B p := by
  have hv := h.base.small.nonneg i j
  have hc := cost_pos h.base.ordinary h.base.charge p
  have hm (q : Label) : (Label.minus (x j) (y j) q).length ≤ 1 := by
    cases q <;> simp [Label.minus]
  have hl := hm (p j)
  generalize he : Label.minus (x j) (y j) (p j) = l at hl ⊢
  cases l with
  | nil => rw [legSum_nil]; split <;> positivity
  | cons v vs =>
    have ht : vs = [] := by simpa using hl
    subst vs
    rw [legSum_cons,legSum_nil,add_zero]
    have hx : v ∈ Label.minus (x j) (y j) (p j) := by rw [he]; simp
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl,add_mul]
      linarith only [single_local h hp hi hx,mul_nonneg hv hc.le]
    rw [ite_eq_right hij,zero_add]
    exact single_cross h hp hi hij hx

theorem light (ho : ∀ j, (p j).Ordinary) : Bound ν x y U B p := by
  refine (light_exchange h.base.free ho hi).trans
    ((Finset.sum_le_sum fun j _ => light_row h hp hi j).trans ?_)
  rw [← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ _),
    ← Finset.mul_sum]
  exact mul_le_of_le_one_left (cost_pos h.base.ordinary h.base.charge p).le
    (by linarith only [h.base.small.row i])

omit hp hi in
theorem Uniform.bound (q : ι → Label) : Bound ν x y U B q := by
  refine WellFounded.induction (measure (degree (ι := ι))).wf q ?_
  intro q ih
  have ht : Previous ν x y U B q := ih
  have hf : Previous ν x y U B (Label.flip ∘ q) := by
    intro p hp
    rw [degree_flip] at hp
    exact ht _ hp
  by_cases h₁ : ∃ i, (q i).Heavy
  · obtain ⟨i,hi⟩ := h₁
    exact heavy h ht hi
  by_cases h₂ : ∃ i, (q i).flip.Heavy
  · obtain ⟨i,hi⟩ := h₂
    exact (bound_flip _).mp (heavy h hf (i := i) hi)
  have hq (i) : (q i).Ordinary :=
    ⟨fun h => h₁ ⟨i,h⟩,fun h => h₂ ⟨i,h⟩⟩
  by_cases h₃ : ∃ i, (q i).Light
  · obtain ⟨i,hi⟩ := h₃
    exact light h ht hi hq
  by_cases h₄ : ∃ i, (q i).flip.Light
  · obtain ⟨i,hi⟩ := h₄
    have hh (j : ι) : (Label.flip (q j)).Ordinary := by
      have hj := hq j
      revert hj
      cases q j <;> simp [Label.Ordinary,Label.Heavy,Label.flip]
    exact (bound_flip _).mp (light h hf (i := i) hi hh)
  have he (i : ι) : q i = .empty := by
    have hl : ¬(q i).Light := fun h => h₃ ⟨i,h⟩
    have hr : ¬(q i).flip.Light := fun h => h₄ ⟨i,h⟩
    have ho := hq i
    revert hl hr ho
    cases q i <;> simp [Label.Ordinary,Label.Heavy,Label.Light,Label.flip]
  simp [Bound,word,cost,he,Label.fee,Label.atom]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Remove
end
