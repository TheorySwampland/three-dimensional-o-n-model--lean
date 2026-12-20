module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Word

/-! The probability of a finite current table with an optional pair
of sources, scalar-phase/README.md, (5). Positivity comes from the
finite spin numerator with these edges removed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open Filter
open scoped Topology

open MeasureTheory
open QFTModel.ONModel3D.StatisticalMechanics.Ising
open QFTModel.ONModel3D.Ising (spinEquiv)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (BoxConfig)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open scoped InnerProductSpace

variable {r : ℕ} {β : ℝ} {S : Finset LatticeBond}

def table (β : ℝ) (S : Finset LatticeBond) (a : ↥S → Digit) : Test :=
  ∏ e : ↥S, factor β e.val (a e)

theorem table_apply (β : ℝ) (S : Finset LatticeBond) (a : ↥S → Digit) (σ : Spins) :
    table β S a σ = ∏ e : ↥S, factor β e.val (a e) σ :=
  ContinuousMap.prod_apply ..

def degree (r : ℕ) (S : Finset LatticeBond) (a : ↥S → Digit) : Index r :=
  ∑ e : ↥S, (a e).val • term r e.val

theorem monomial_nsmul (n : ℕ) (p : Index r) (η : BoxConfig r) :
    monomial (n • p) η = monomial p η ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul,monomial_add,ih,pow_succ]

theorem fill_table (b : Colour) (β : ℝ) (hS : S ⊆ core r) (a : ↥S → Digit)
    (σ : Spins) (η : BoxConfig r) :
    table β S a (fillRegion (box r) σ (patternEquiv (box r) η)) =
      (∏ e : ↥S, weight4 β (a e)) * monomial (degree r S a) η *
        Real.exp (-(∑ e ∈ S, strength b r β e * monomial (term r e) η)) := by
  simp only [table_apply,factor_apply,fun e : ↥S => fill_bond (hS e.property) σ η,
    Finset.prod_mul_distrib, degree,monomial_sum,monomial_nsmul]
  rw [← Real.exp_sum,Finset.sum_neg_distrib]
  congr 3
  rw [← Finset.sum_coe_sort S (fun e => strength b r β e * monomial (term r e) η)]
  exact Finset.sum_congr rfl fun e _ => by
    rw [strength,coupling_interior (mem_core.mp (hS e.property))]

def realizes (r : ℕ) (F : Test) (p : Index r) : Prop :=
  ∀ η : BoxConfig r, F (fillRegion (box r) (fun _ => spinEquiv true)
    (patternEquiv (box r) η)) = monomial p η

theorem vol_table (b : Colour) (β : ℝ) (hS : S ⊆ core r) (a : ↥S → Digit)
    {F : Test} {p : Index r} (hf : realizes r F p) :
    readings (vol b β r) (F * table β S a) =
      ((∏ e : ↥S, weight4 β (a e)) *
        numerator (bonds r \ S) (term r) (strength b r β) (p + degree r S a)) /
          numerator (bonds r) (term r) (strength b r β) 0 := by
  rw [vol_integral]
  apply congrArg (· / _)
  rw [numerator,Finset.mul_sum]
  have hs : S ⊆ bonds r := fun e he => internal_mem (mem_core.mp (hS he))
  refine Finset.sum_congr rfl fun η _ => ?_
  have he :
      Real.exp (-(∑ e ∈ S, strength b r β e * monomial (term r e) η)) *
        boltzmann (bonds r) (term r) (strength b r β) η =
      boltzmann (bonds r \ S) (term r) (strength b r β) η := by
    rw [boltzmann,boltzmann,← Real.exp_add,← Finset.sum_sdiff hs,add_comm (∑ e ∈ bonds r \ S, _),neg_add_cancel_left]
  rw [ContinuousMap.mul_apply,hf η,fill_table b β hS,monomial_add,← he]
  ac_rfl

theorem table_nonneg (b : Colour) (hb : 0 < β) (S : Finset LatticeBond)
    (a : ↥S → Digit) {F : Test} (hf : ∀ᶠ r in atTop, ∃ p, realizes r F p) :
    0 ≤ readings (state b β) (F * table β S a) := by
  refine ge_of_tendsto (((continuous_readings_test _).tendsto _).comp (tendsto_vol b hb.le)) ?_
  filter_upwards [hf,eventually_core S] with r hr hs
  obtain ⟨p,hp⟩ := hr
  change 0 ≤ readings (vol b β r) (F * table β S a)
  rw [vol_table b β hs a hp]
  exact div_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => (weight4_pos hb _).le)
    (numerator_nonneg _ _ _ (fun e _ => strength_nonneg b hb.le e) _))
    (ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin.partition_pos _ _ _).le

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
end
