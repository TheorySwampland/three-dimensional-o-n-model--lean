module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Remove.Receiver

/-! Ordinary labels use the empty background. At the same center the two legs simply remove a single short dipole. -/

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

theorem single_cross (hij : i ≠ j) (hv : v ∈ Label.minus (x j) (y j) (p j)) :
    F₀ v ≤ (1/4)*V i j*cost U B p := by
  obtain ⟨he,ha,hc⟩ := Label.light_take hi (x i) (y i) h.base.ordinary B
  obtain ⟨hf,hb,hd,hm⟩ := Label.light_give hv h.base.ordinary B
  have ht := hp.pair hij (s := (p i).neutral) (t := (p j).give) (by omega) ha hb hc hd
  have hu : allowed x y ∅ i u₀ := by
    unfold allowed
    rcases hi with he|he|he|he <;> simp [he,Label.plus]
  have hv' : allowed y x ∅ j v := hm.symm.imp_right fun h => ⟨Finset.notMem_empty _,h⟩
  have hh := h.base.local_bound i j hij ∅ (Finset.empty_subset _) _ _ hu hv'
  simp only [background,Finset.prod_empty,factor,Finset.notMem_empty,ite_false,
    mul_one,corr_one] at hh
  unfold term
  refine (mul_le_mul ht hh (leg_nonneg h.base.free ..)
    ((corr_nonneg h.base.free _).trans ht)).trans_eq ?_
  rw [← price_light h.base.ordinary]
  ring

theorem single_local (hv : v ∈ Label.minus (x i) (y i) (p i)) :
    F₀ v ≤ cost U B p/4 := by
  have hs : p i = .dipPos ∨ p i = .dipNeg := by
    rcases hi with he|he|he|he <;> simp [he,Label.minus] at hv ⊢
  have hU := h.base.ordinary
  have h₀ : Label.atom (x i) (y i) (p i) = evaluation u₀ / evaluation v ∧
      leg ν 1 u₀ v = U := by
    rcases hs with he|he
    · simp only [he,Label.minus,List.mem_singleton] at hv
      exact ⟨by rw [he,hv]; rfl,by
        rw [leg,one_mul,hv,he,Label.plus,corr_dipole h.base.free,h.base.diagonal]⟩
    simp only [he,Label.minus,List.mem_singleton] at hv
    exact ⟨by rw [he,hv]; rfl,by
      rw [leg,one_mul,hv,he,show Label.plus (x i) (y i) .dipNeg = y i from rfl,← corr_inv,inv_div,corr_dipole h.base.free,h.base.diagonal]⟩
  have hx : Label.fee U B .empty = (4*U)⁻¹ * Label.fee U B (p i) := by
    rcases hs with he|he <;> rw [he,Label.fee,Label.fee,inv_mul_cancel₀ (by positivity)]
  have ha : Label.atom (x i) (y i) .empty =
      Label.atom (x i) (y i) (p i) * (evaluation v / evaluation u₀) := by
    rw [h₀.1,Label.atom,div_mul_div_cancel,div_self']
  have hh := hp (Function.update p i .empty) (by
    have ht := degree_update p i .empty
    rcases hs with he|he <;> rw [he,Label.degree,Label.degree] at ht <;> omega)
  rw [Bound,cost_update hx,word_update ha,← mul_div_assoc] at hh
  rw [term,h₀.2]
  exact (mul_le_mul_of_nonneg_right hh hU.le).trans_eq (by field_simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Remove
end
