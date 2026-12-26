module

public import ONModel3D.StatisticalMechanics.Cylinder.Copy.Dimension
import Mathlib.Tactic

/-! In a set of energies bounded above each nonzero finite-dimensional
space contributes a fixed positive lower bound to the heat sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Copy

open Module Filter

theorem rank_pos {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (hf : Module.Finite ℂ M) (hp : Nontrivial M) : 0 < finrank ℂ M := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup ℂ
  exact Module.finrank_pos

theorem support_of_summable
    {P : ℝ → ℕ} {a : ℝ} (ha : a ≤ 0)
    (hh : Summable (fun E => (P E : ℝ) * Real.exp (a*E)))
    {I : Set ℝ} (hI : BddAbove I) :
    {E | E ∈ I ∧ P E ≠ 0}.Finite := by
  obtain ⟨m,hm⟩ := hI
  have h := hh.tendsto_cofinite_zero.eventually_lt_const (Real.exp_pos (a*m))
  refine (eventually_cofinite.mp h).subset ?_
  rintro e ⟨he,hp⟩
  have hd : (1:ℝ) ≤ P e := by exact_mod_cast Nat.pos_of_ne_zero hp
  exact not_lt_of_ge ((Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hm he) ha)).trans
    (le_mul_of_one_le_left (Real.exp_pos _).le hd))

variable {N d L : ℕ+} {β ρ lead c ε : ℝ} {R : Action N d} {p : Option Momentum} {r : ℕ}

theorem summable (hT : TraceEstimate β ρ lead c L R p r ε) :
    Summable (fun E : ℝ => (finrank ℂ (copies β lead L R p {E}) : ℝ) *
      Real.exp (-(r:ℝ) * L.val * E)) := by
  obtain ⟨_,_,ht,_⟩ := hT.2
  exact ht.summable

theorem finite_support (hT : TraceEstimate β ρ lead c L R p r ε)
    {I : Set ℝ} (hI : BddAbove I) :
    {E | E ∈ I ∧ copies β lead L R p {E} ≠ ⊥}.Finite :=
  by
    have hu := support_of_summable (P := fun E => finrank ℂ (copies β lead L R p {E}))
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg r)) (Nat.cast_nonneg L.val))
      (summable hT) hI
    refine hu.subset ?_
    rintro e ⟨he,hp⟩
    exact ⟨he,Nat.ne_of_gt (rank_pos (hT.1 e) (Submodule.nontrivial_iff_ne_bot.mpr hp))⟩

theorem zero_lead (hT : TraceEstimate β ρ 0 c L R p r ε) (E : ℝ) :
    copies β 0 L R p {E} = ⊥ := by
  have he (e : ℝ) : copies β 0 L R p {e} = copies β 0 L R p {E} := by
    ext F
    simp only [mem_singleton,IsCopy,zero_mul]
  by_contra hn
  have hi := finite_support hT (I := Set.Iic 0) ⟨0,fun _ h => h⟩
  exact Set.Iic_infinite (0:ℝ) (hi.subset fun e h => ⟨h,by rw [he e]; exact hn⟩)

theorem independent_of_trace (hT : TraceEstimate β ρ lead c L R p r ε) :
    iSupIndep (fun E : ℝ => copies β lead L R p {E}) := by
  by_cases h : lead = 0
  · subst lead
    intro e
    change Disjoint (copies β 0 L R p {e}) _
    rw [zero_lead hT e]
    exact disjoint_bot_left
  exact independent β h L R p

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Copy
end
