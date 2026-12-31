module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Iteration.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Region

/-! Rotate an observation together with its word. Every slice
in the trial is internal, so no value of the exterior extension
enters the rotated sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage

open Filter Finset Reference
open Recovery.Letter (Word)
open Carrier.Contact (Words)
open scoped Topology Classical

open Carrier
open Carrier.Tier (Symmetric average rotate average_apply)
open Carrier.Spin (carryWord)
open Recovery.Letter.Restart.Symmetry (Group3 site digit site_add site_box)
open Meet.Reading (project)
open Reflect (slice windowField partialField)
open Reflect.Trial (payment payment_mono payment_scale payment_sum Admissible)
open Trial (Strong Large Transfer defect)

variable {A : Type} [Nonempty A] {m n r L R B M C₀ L₀ : ℕ}
    {β : Group3 →* Equiv.Perm A} {i : Site} {f : ∀ s, Word A s → ℝ} {D η K c : ℝ}

section

theorem carry_slice (β : Group3 →* Equiv.Perm A) (g : Group3)
    (hi : i ∈ box n) (hm : n+m ≤ R) (x : Word A R) :
    slice (site g.1 i) m (carryWord β g R x) = carryWord β g m (slice i m x) := by
  rw [Reflect.slice_energy_word (Balance.move_inside ((site_box g.1 _ _).mp hi) hm),
    Reflect.slice_energy_word (Balance.move_inside hi hm)]
  funext j
  refine congrArg (fun k => β g (x k)) (Subtype.ext ?_)
  change (site g.1).symm (site g.1 i + j.val) = i + (site g.1).symm j.val
  apply (site g.1).injective
  rw [site_add,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem on_sites (f : ∀ s, Word A s → ℝ) (m n : ℕ) (x : Word A R) :
    windowField f m n x = ∑ i : ↥(box n), ∑ j ∈ range (m+1), f j (slice i.val j x) := by
  rw [windowField,← sum_attach (box n)]
  rfl

theorem rotate_window (β : Group3 →* Equiv.Perm A) (g : Group3)
    (h : n+m ≤ R) (x : Word A R) :
    windowField (rotate β g f) m n x = windowField f m n (carryWord β g R x) := by
  rw [on_sites,on_sites]
  refine Fintype.sum_equiv (digit g.1 n) _ _ fun i => sum_congr rfl fun j hj => ?_
  exact congrArg (f j) (carry_slice β g i.property
    ((Nat.add_le_add_left (Nat.le_of_lt_succ (mem_range.mp hj)) _).trans h) x).symm

theorem average_window (β : Group3 →* Equiv.Perm A)
    (f : ∀ s, Word A s → ℝ) (m n : ℕ) (x : Word A R) :
    windowField (average β f) m n x = (Fintype.card Group3:ℝ)⁻¹ *
      ∑ g, windowField (rotate β g f) m n x := by
  unfold windowField partialField
  simp only [average_apply,rotate]
  symm
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm,mul_sum]

omit [Nonempty A] in
theorem average_twice (β : Group3 →* Equiv.Perm A) (f : ∀ s, Word A s → ℝ) :
    average β (average β f) = average β f := by
  have hc : (0:ℝ) < Fintype.card Group3 := Nat.cast_pos.mpr Fintype.card_pos
  funext r x
  rw [average_apply]
  simp only [Tier.average_carry,sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ hc.ne']

end

/-! Transport trial couplings by the cubic action. The outer
agreement, the complete column bound, and every translated local
row keep the same cost. -/

section

def rotatePair (β : Group3 →* Equiv.Perm A) (g : Group3)
    (ξ : Word A R → Word A R → ℝ) (x z : Word A R) : ℝ :=
  ξ ((carryWord β g R).symm x) ((carryWord β g R).symm z)

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {ξ : Word A R → Word A R → ℝ}

theorem rotate_pair (hs : Symmetric β p) (g : Group3)
    (h : Reflect.Trial.Admissible p m r n D ξ) (hw : n+m ≤ R) :
    Reflect.Trial.Admissible p m r n D (rotatePair β g ξ) := by
  let e := carryWord β g R
  have he (x z : Word A R) : rotatePair β g ξ (e x) (e z) = ξ x z := by
    simp only [rotatePair,e,Equiv.symm_apply_apply]
  constructor
  · exact fun x z => h.nonneg _ _
  · intro x z hx
    obtain ⟨u,rfl⟩ := e.surjective x
    obtain ⟨v,rfl⟩ := e.surjective z
    rw [he] at hx
    have ho : project (sdiff_subset : box R \ box r ⊆ box R) u = project sdiff_subset v := by
      funext j
      obtain ⟨hj,hj'⟩ := mem_sdiff.mp j.property
      have ht := h.outer u v hx j.val hj'
      rw [Carrier.extend,Carrier.extend,dite_eq_left hj,dite_eq_left hj] at ht
      exact ht
    apply Reflect.Trial.outer_letters
    unfold e
    rw [Spin.Drive.project_carry,Spin.Drive.project_carry,ho]
  · intro z
    obtain ⟨v,rfl⟩ := e.surjective z
    rw [← Equiv.sum_comp e (fun x => rotatePair β g ξ x (e v))]
    simp only [he]
    exact (h.column v).trans_eq (congrArg (D * ·) (hs.mass g R v).symm)
  · intro j hj y
    obtain ⟨u,rfl⟩ := (site g.1).surjective j
    obtain ⟨w,rfl⟩ := (carryWord β g m).surjective y
    have hu := (site_box g.1 _ _).mpr hj
    rw [hs.mass]
    refine le_trans (le_of_eq ?_) (h.row u hu w)
    rw [sum_filter,sum_filter]
    refine Fintype.sum_equiv e.symm _ _ fun x => ?_
    obtain ⟨v,rfl⟩ := e.surjective x
    rw [Equiv.symm_apply_apply,carry_slice β g hu hw]
    refine if_congr (carryWord β g m).injective.eq_iff ?_ rfl
    exact Fintype.sum_equiv e.symm _ _ fun z => by
      obtain ⟨w,rfl⟩ := e.surjective z
      rw [Equiv.symm_apply_apply,he]

theorem strong_rotate (hs : Symmetric β p) (g : Group3) (h : Strong p f L m r n R η)
    (hw : n+m ≤ R) (ha : n+3*L ≤ R) :
    Strong p (rotate β g f) L m r n R η := by
  intro D hD ξ hξ
  refine le_trans (le_of_eq ?_) (h D hD _ (rotate_pair hs g hξ hw))
  unfold payment
  refine Fintype.sum_equiv (carryWord β g R) _ _ fun x =>
    Fintype.sum_equiv (carryWord β g R) _ _ fun z => ?_
  simp only [rotatePair,Equiv.symm_apply_apply,defect,rotate_window β g ha,hs.mass]

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
