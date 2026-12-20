module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Source
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Mark
import Mathlib.Tactic.Linarith

/-! A finite cut cannot have one single-copy edge as its only nonzero
edge, scalar-phase/README.md (5) and §4.4. Flip the spins in the cut's
finite side after removing all its crossing bonds from the numerator. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open Filter MeasureTheory
open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit (BoxConfig)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin

variable {r : ℕ} {β : ℝ} {S : Finset Site} {e : LatticeBond}

private noncomputable def cutEdges (S : Finset Site) : Finset LatticeBond :=
  (incidentBonds S).filter (Spans S)

private theorem mem_cutEdges : e ∈ cutEdges S ↔ Spans S e := by
  rw [cutEdges,Finset.mem_filter]
  refine and_iff_right_of_imp fun h => mem_incident.mpr ?_
  exact or_iff_not_imp_right.mpr h.mpr

private def flipCut (r : ℕ) (S : Finset Site) : BoxConfig r :=
  fun v => decide (v.val ∉ S)

private theorem atom_flipCut (hs : S ⊆ box r) (x : Site) :
    monomial (atom r x) (flipCut r S) = if x ∈ S then -1 else 1 := by
  by_cases hx : x ∈ box r
  · rw [mono_atom hx]
    by_cases he : x ∈ S <;> simp [flipCut,sign,he]
  · have he : x ∉ S := fun h => hx (hs h)
    rw [atom,dite_eq_right hx,monomial_zero,ite_eq_right he]

private theorem term_flipCut (hs : S ⊆ box r) (f : LatticeBond) :
    monomial (term r f) (flipCut r S) = if Spans S f then -1 else 1 := by
  rw [term,monomial_add,atom_flipCut hs,atom_flipCut hs]
  by_cases hx : f.1 ∈ S <;> by_cases hy : target f ∈ S <;> simp [Spans,hx,hy]

private theorem cut_numerator (hs : S ⊆ box r) (he : Spans S e) (k : LatticeBond → ℝ) :
    numerator (bonds r \ cutEdges S) (term r) k (term r e) = 0 := by
  let W := boltzmann (bonds r \ cutEdges S) (term r) k
  have hw (η : BoxConfig r) : W (multiplySpins (flipCut r S) η) = W η := by
    unfold W boltzmann
    refine congrArg Real.exp (Finset.sum_congr rfl fun f hf => ?_)
    have hn : ¬ Spans S f := mt mem_cutEdges.mpr (Finset.mem_sdiff.mp hf).2
    rw [monomial_multiply,term_flipCut hs,ite_eq_right hn,one_mul]
  let F (η : BoxConfig r) := W η * monomial (term r e) η
  have h : -(∑ η, F η) = ∑ η, F η := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_bijective (multiplySpins (flipCut r S))
      (multiplySpins_involutive _).bijective _ _ fun η => ?_
    unfold F
    rw [hw,monomial_multiply,term_flipCut hs,ite_eq_left he,neg_one_mul,mul_neg]
  change (∑ η, F η) = 0
  linarith only [h]

private def singleDigit (S : Finset Site) (e : LatticeBond) (i : ↥(cutEdges S)) : Digit :=
  if i.val = e then 1 else 0

private theorem degree_singleDigit (r : ℕ) (he : Spans S e) :
    degree r (cutEdges S) (singleDigit S e) = term r e := by
  let i : ↥(cutEdges S) := ⟨e,mem_cutEdges.mpr he⟩
  rw [degree,Finset.sum_eq_single i]
  · simp [singleDigit,i]
  · intro j _ hj
    have hn : j.val ≠ e := fun h => hj (Subtype.ext h)
    simp [singleDigit,hn]
  · simp

private theorem cut_null (b : Colour) (hb : 0 < β) (he : Spans S e) :
    current b hb (cylinder (cutEdges S) (singleDigit S e)) = 0 := by
  apply (measureReal_eq_zero_iff).mp
  rw [current_cylinder]
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_vol_readings b hb.le _)
    tendsto_const_nhds ?_
  filter_upwards [eventually_subset_box S,eventually_core (cutEdges S)] with r hs hc
  have h1 : realizes r 1 0 := fun η => by rw [monomial_zero]; rfl
  have hv := vol_table b β hc (singleDigit S e) h1
  rw [one_mul,zero_add,degree_singleDigit r he,cut_numerator hs he,mul_zero,zero_div] at hv
  exact hv

theorem ae_even (b : Colour) {β : ℝ} (hb : 0 < β) : ∀ᵐ ω ∂current b hb, EvenLine ω := by
  unfold EvenLine
  refine ae_all_iff.mpr fun S => ae_all_iff.mpr fun e => ?_
  by_cases hs : Spans S e
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp (cut_null b hb hs)] with ω hω _ he
    by_contra h
    refine hω fun i => ?_
    by_cases hi : i.val = e
    · simp [singleDigit,hi,he]
    · rw [singleDigit,ite_eq_right hi]
      exact not_ne_iff.mp fun hn => h ⟨i.val,mem_cutEdges.mp i.property,hi,hn⟩
  · exact Eventually.of_forall fun _ h => (hs h).elim

theorem ae_joint_even (hb : 0 < β) : ∀ᵐ ω ∂law hb, EvenLine ω.1 ∧ EvenLine ω.2 := by
  change ∀ᵐ ω ∂(current true hb).prod (current false hb), EvenLine ω.1 ∧ EvenLine ω.2
  exact (Measure.quasiMeasurePreserving_fst.ae (ae_even true hb)).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_even false hb))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
