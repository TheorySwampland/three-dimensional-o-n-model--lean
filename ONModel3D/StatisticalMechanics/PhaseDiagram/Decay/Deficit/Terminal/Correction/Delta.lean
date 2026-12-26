module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Contract.Test

/-! The low differences of cumulants and their shifted moments. Separating the
block of one slot gives the recursion used to read each order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Correction

open Finset Table.Partition Table.Partition.Series

variable {Ω V I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    {E H : (Ω → ℝ) → ℝ} {Q : V → Ω → ℝ} {u : V → ℝ}

/-- Cumulant in the kept state minus the translated zero-field cumulant. -/
def delta (E H : (Ω → ℝ) → ℝ) (Q : V → Ω → ℝ) (u : V → ℝ) (x : J → V) : ℝ :=
  Tensor.joint H Q x - (Tensor.joint E Q x +
    if Fintype.card J = 1 then ∏ a, u (x a) else 0)

/-- Kept expectation of a zero-field Appell table with an additional linear shift. -/
def read (E H : (Ω → ℝ) → ℝ) (Q : V → Ω → ℝ) (u : V → ℝ) (x : J → V) : ℝ :=
  H (shifted E Q u x)

theorem delta_equiv [Nonempty I] (e : I ≃ J) (x : J → V) :
    delta E H Q u (x ∘ e) = delta E H Q u x := by
  rw [delta,delta,joint_equiv H Q e,joint_equiv E Q e,Fintype.card_congr e,
    show ∏ a, u ((x ∘ e) a) = _ from e.prod_comp (fun a => u (x a))]

theorem read_equiv (e : I ≃ J) (x : J → V) :
    read E H Q u (x ∘ e) = read E H Q u x :=
  congrArg H (shifted_equiv E Q u e x)

theorem delta_symmetric [Nonempty J] :
    Table.Symmetric.IsSymmetric (delta (J := J) E H Q u) :=
  fun e x => delta_equiv e x

omit [Fintype J] in
def cumulants (E H : (Ω → ℝ) → ℝ) (Q : V → Ω → ℝ) (u : V → ℝ)
    (x : J → V) : Series J ℝ :=
  cumul H (fun i => Q (x i)) - coefficients (Contract.centered E Q u) x

omit [Fintype J] in
theorem cumulants_apply {B : Finset J} (hb : B.Nonempty) (x : J → V) :
    cumulants E H Q u x B = delta E H Q u (fun a : ↥B => x a.val) := by
  rw [cumulants,Series.sub_apply,cumul_apply,cumulant_block _ _ _ hb,delta,Fintype.card_coe]
  rfl

omit [Fintype J] in
theorem read_expo (hH : LinearOn H Q) (hone : H (fun _ => 1) = 1)
    (x : J → V) (B : Finset J) :
    read E H Q u (fun a : ↥B => x a.val) = expo (cumulants E H Q u x) B := by
  unfold read
  refine Eq.trans (congrArg H (funext fun ω => (Contract.wick_centered E Q u x B ω).symm)) ?_
  rw [mean_wick (hH _ x),← expo_cumulant hone,cumulants,sub_eq_add_neg,expo_add]

theorem read_all (hH : LinearOn H Q) (hone : H (fun _ => 1) = 1) (x : J → V) :
    read E H Q u x = expo (cumulants E H Q u x) univ :=
  (read_equiv (E := E) (H := H) (Q := Q) (u := u) (Equiv.subtypeUnivEquiv (α := J) mem_univ) x).symm.trans
    (read_expo hH hone x univ)

theorem delta_all [Nonempty J] (x : J → V) :
    cumulants E H Q u x univ = delta E H Q u x := by
  rw [cumulants_apply univ_nonempty]
  have : Nonempty ↥(univ : Finset J) := univ_nonempty.to_subtype
  exact delta_equiv (Equiv.subtypeUnivEquiv (α := J) mem_univ) x

/-- All proper blocks containing the distinguished position. -/
def others (i : J) : Finset (Finset J) :=
  (univ.erase i).powerset.erase (univ.erase i)

theorem split (hH : LinearOn H Q) (hone : H (fun _ => 1) = 1) (i : J) (x : J → V) :
    read E H Q u x = delta E H Q u x + ∑ A ∈ others i,
      delta E H Q u (fun a : ↥(insert i A) => x a.val) *
        read E H Q u (fun a : ↥(insert i A)ᶜ => x a.val) := by
  have : Nonempty J := ⟨i⟩
  let Y := univ.erase i
  have hi : i ∉ Y := notMem_erase _ _
  have he : insert i Y = univ := insert_erase (mem_univ i)
  rw [read_all hH hone,← he,expo_insert _ hi,Series.mul_apply,
    ← add_sum_erase _ _ (mem_powerset.mpr (show Y ⊆ Y from subset_rfl)),
    slot_apply _ hi,Finset.sdiff_self,expo_empty,mul_one,he,delta_all]
  refine congrArg _ (sum_congr rfl fun A ha => ?_)
  have hm : A ⊆ Y := mem_powerset.mp (mem_erase.mp ha).2
  have he' : Y \ A = (insert i A)ᶜ := by
    ext j
    simp [Y]
  rw [slot_apply _ (fun h => hi (hm h)),cumulants_apply (insert_nonempty _ _),
    he',read_expo hH hone]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Correction
end
