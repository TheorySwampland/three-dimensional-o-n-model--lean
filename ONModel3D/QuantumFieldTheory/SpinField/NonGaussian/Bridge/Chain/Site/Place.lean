module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Fade

/-! Weighted sites on a sequence of finite graphs. Each mark window forms one normalized pair with the averaged double unit, and these pairs already control any finite sum of mark windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site

open MeasureTheory Filter Signed
open scoped ENNReal Topology
variable {P ι : Type} {l : Filter ι}

/-- One finite graph with a base window, leg windows, mark windows, and weighted sites carrying
the units of a single and of a double leg. -/
structure Place (P : Type) where
  I : Type
  E : Type
  [finite : Fintype I]
  [decidable : DecidableEq I]
  [inhabited : Nonempty I]
  [edges : Fintype E]
  graph : Graph I E
  w : I → ℝ
  leg : P → I → ℝ
  mark : ℕ → I → ℝ
  weight : I → ℝ
  single : I → ℝ
  double : I → ℝ
  ordinary : 0 ≤ w
  unit : variance graph w 1 = 1
  leg_nonneg : ∀ p, 0 ≤ leg p
  mark_nonneg : ∀ k, 0 ≤ mark k
  weight_nonneg : 0 ≤ weight
  single_nonneg : 0 ≤ single
  double_nonneg : 0 ≤ double

attribute [instance] Place.finite Place.decidable Place.inhabited Place.edges

namespace Place
variable (A : Place P)

/-- The averaged double unit as a mark window. -/
def centre : A.I → ℝ := A.weight * A.double

theorem centre_nonneg : 0 ≤ A.centre := mul_nonneg A.weight_nonneg A.double_nonneg

/-- The sum of the first n mark windows. -/
def marks (n : ℕ) : A.I → ℝ := ∑ k ∈ Finset.range n, A.mark k

theorem marks_nonneg (n : ℕ) : 0 ≤ A.marks n := Finset.sum_nonneg fun k _ => A.mark_nonneg k

/-- The experiment with the averaged unit and one mark window. -/
def pair (k : ℕ) : Trial Bool where
  I := A.I
  E := A.E
  graph := A.graph
  w := A.w
  W := fun j => if j then A.centre else A.mark k
  V := A.centre + A.mark k
  ordinary := A.ordinary
  double := fun j => by cases j; exacts [A.mark_nonneg k,A.centre_nonneg]
  positive := add_nonneg A.centre_nonneg (A.mark_nonneg k)
  envelope := fun j => by
    cases j
    · exact le_add_of_nonneg_left A.centre_nonneg
    · exact le_add_of_nonneg_right (A.mark_nonneg k)
  unit := A.unit

/-- The experiment whose time window is the averaged unit with the first n mark windows. -/
def full (n : ℕ) : Trial Empty where
  I := A.I
  E := A.E
  graph := A.graph
  w := A.w
  W := Empty.elim
  V := A.centre + A.marks n
  ordinary := A.ordinary
  double := fun j => j.elim
  positive := add_nonneg A.centre_nonneg (A.marks_nonneg n)
  envelope := fun j => j.elim
  unit := A.unit

theorem dose_full (n : ℕ) {r : A.I → ℝ} (hr : r ≤ 1) :
    Marks.dose (A.full n).V 1 r ≤ ∑ k ∈ Finset.range (n+1), Marks.dose (A.pair k).V 1 r := by
  have hc : 0 ≤ Marks.dose A.centre 1 r := Marks.dose_nonneg A.centre_nonneg hr
  have hk (k : ℕ) : 0 ≤ Marks.dose (A.mark k) 1 r := Marks.dose_nonneg (A.mark_nonneg k) hr
  have ha (u v : A.I → ℝ) : Marks.dose (u+v) 1 r = Marks.dose u 1 r + Marks.dose v 1 r := by
    simp only [Marks.dose,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  have hs : Marks.dose (A.marks n) 1 r = ∑ k ∈ Finset.range n, Marks.dose (A.mark k) 1 r := by
    simp only [Marks.dose,marks,Finset.sum_apply,Finset.sum_mul]
    exact Finset.sum_comm
  change Marks.dose (A.centre+A.marks n) 1 r ≤ ∑ k ∈ _, Marks.dose (A.centre+A.mark k) 1 r
  rw [ha,hs]
  simp only [ha]
  rw [Finset.sum_range_succ]
  have := Finset.sum_le_sum fun k (_ : k ∈ Finset.range n) =>
    le_add_of_nonneg_left (a := Marks.dose (A.mark k) 1 r) hc
  linarith only [this,hc,hk n]

end Place

/-- The standing hypotheses along a filter: the sites carry a probability weight, the leg
windows and the averaged single unit stay below multiples of the base window, and every pair is a
normalized sequence of experiments. -/
structure Regular (A : ι → Place P) (C : P → ℝ) (D : ℝ) (l : Filter ι) : Prop where
  mass : ∀ i, ∑ x, (A i).weight x = 1
  leg_le : ∀ i p, (A i).leg p ≤ C p • (A i).w
  site_le : ∀ i, (A i).weight * (A i).single ≤ D • (A i).w
  pair : ∀ k, Sequence (fun i => (A i).pair k) l

private theorem pow_sum_le {K : Type*} (S : Finset K) {f : K → ℝ} (hf : ∀ k ∈ S, 0 ≤ f k)
    (hS : S.Nonempty) (m : ℕ) : (∑ k ∈ S, f k)^m ≤ (S.card:ℝ)^m * ∑ k ∈ S, f k^m := by
  obtain ⟨j,hj,hm⟩ := S.exists_max_image f hS
  have h₁ : ∑ k ∈ S, f k ≤ S.card * f j := by
    simpa using Finset.sum_le_card_nsmul S f (f j) hm
  refine (pow_le_pow_left₀ (Finset.sum_nonneg hf) h₁ m).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun k => f k^m)
    (fun k hk => pow_nonneg (hf k hk) m) hj) (by positivity)

variable {A : ι → Place P} {C : P → ℝ} {D : ℝ}

/-- Finite sums of mark windows inherit the control of the pairs. -/
theorem Regular.full (h : Regular A C D l) (n : ℕ) : Sequence (fun i => (A i).full n) l where
  second := (h.pair 0).second
  time m := by
    choose B hB using fun k => (h.pair k).time m
    refine ⟨((n+1:ℕ):ℝ)^m * ∑ k ∈ Finset.range (n+1), B k,?_⟩
    filter_upwards [(Finset.eventually_all (Finset.range (n+1))).mpr fun k _ => hB k] with i hi
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hi) (by positivity))
    have hc (k : ℕ) : Integrable (fun r => Marks.dose ((A i).pair k).V 1 r^m)
        (Marks.ensemble (A i).graph (A i).w 1) :=
      Marks.ensemble_integrable _ (A i).ordinary 1 ((Marks.dose_cont _ 1).pow m)
    change ∫ r, Marks.dose ((A i).full n).V 1 r^m ∂Marks.ensemble (A i).graph (A i).w 1 ≤
      _ * ∑ k ∈ _, ∫ r, Marks.dose ((A i).pair k).V 1 r^m ∂Marks.ensemble (A i).graph (A i).w 1
    rw [← integral_finsetSum _ fun k _ => hc k,← integral_const_mul]
    refine integral_mono_ae (Marks.ensemble_integrable _ (A i).ordinary 1
      ((Marks.dose_cont _ 1).pow m)) ((integrable_finsetSum _ fun k _ => hc k).const_mul _)
      ((Marks.ensemble_bound (A i).graph (A i).w 1).mono fun r hr => ?_)
    refine (pow_le_pow_left₀ (Marks.dose_nonneg ((A i).full n).positive hr.2)
      ((A i).dose_full n hr.2) m).trans ?_
    simpa using pow_sum_le (Finset.range (n+1)) (f := fun k => Marks.dose ((A i).pair k).V 1 r)
      (fun k _ => Marks.dose_nonneg ((A i).pair k).positive hr.2) (by simp) m
  vacuum S := by
    refine ⟨1,.of_forall fun i => le_of_eq ?_⟩
    obtain rfl : S = ∅ := Finset.eq_empty_of_isEmpty S
    simp [Trial.read,Panel.background,Panel.average,Probe.harmonic,Probe.signs,Probe.doubled,
      Sector.residual_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site
end
