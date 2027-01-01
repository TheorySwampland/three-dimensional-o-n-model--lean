module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Units
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Ring

/-! Use a period unit at or below a fixed fraction of every leg.
The change in normalization is bounded uniformly for the whole tree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open Speed.Depth.Radial.Magnetic.Word
open QFTInfra.Foundation (radius)
variable {κ J E : Type} [CommRing J] [SeminormedAddCommGroup E]
    {χ : J →+ E} {F : Frame κ} {b : Book κ}
    {L : Space J →ₗ[J] J} {D : Module.End J (κ → J)}
    {C H K a r s : ℝ} {v w : Family} {U : Item → Prop}
    {t : Leg → Spacing} {m : Leg → J}

def snap (F : Frame κ) (r : ℝ) (x : Leg) := F.tone (F.octave (x.2.1.val/r))

theorem snap_grid (F : Frame κ) (r : ℝ) (x : Leg) :
    F.period ^ F.octave (snap F r x).val = (snap F r x).val :=
  Slot.tuned_of_power F (p := F.octave (x.2.1.val/r)) rfl

theorem snap_range (F : Frame κ) (hr : 0 < r) (x : Leg) :
    r * (snap F r x).val ≤ x.2.1.val ∧ x.2.1.val ≤ r * F.period * (snap F r x).val := by
  have hh := Room.octave_bounds F (div_pos x.2.1.property hr)
  rw [mul_comm r, mul_assoc r,mul_comm r]
  exact ⟨(le_div_iff₀ hr).mp hh.1,(div_le_iff₀ hr).mp (by
    rw [mul_comm F.period]
    exact hh.2.le)⟩

theorem snap_smaller (F : Frame κ) (hr : 1 ≤ r) : Smaller (snap F r) :=
  fun x => (le_mul_of_one_le_left (snap F r x).property.le hr).trans
    (snap_range F (zero_lt_one.trans_le hr) x).1

def Chains (F : Frame κ) (v : Family) : Prop :=
  ∀ i, (v.2 i).marks ≠ 0 →
    F.period^(F.octave (v.2 i).first) = (v.2 i).first

theorem Chains.tuned (hv : Chains F v) (r : ℝ) : F.Tuned (chart (snap F r) v) := by
  intro i
  have he := hv i
  change F.period ^ F.octave (edit (snap F r) (v.2 i)).first = _
  change _ = (edit (snap F r) (v.2 i)).first
  generalize v.2 i = y at he ⊢
  cases y with
  | inl x => exact snap_grid F r x
  | inr x => exact he (Nat.succ_ne_zero _)

theorem Rate.product (hr : Rate χ C a) {ι : Type} (I : Finset ι)
    (f : ι → J) (hh : ∀ i ∈ I, ‖χ (f i)‖ ≤ H) : ‖χ (∏ i ∈ I, f i)‖ ≤ H^I.card := by
  induction I using Finset.induction_on with
  | empty => rw [prod_empty,card_empty,pow_zero]; exact hr.unit
  | @insert i I hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,pow_succ']
    have hu := hh i (mem_insert_self _ _)
    exact (hr.mul _ _).trans (mul_le_mul hu (ih fun j hj => hh j (mem_insert_of_mem hj))
      (norm_nonneg _) ((norm_nonneg _).trans hu))

theorem Rate.retune (hr : Rate χ C a) (hH : 1 ≤ H)
    (hm : ∀ x, ‖χ (m x)‖ ≤ H) (v : Family) (t : Leg → Spacing) :
    ‖χ (∏ i, factor m (v.2 i))‖ * fee C a (chart t v) ≤ fee (H*C) a v := by
  have hx := hr.product univ (fun i => factor m (v.2 i)) (H := H) (by
    intro i _
    cases v.2 i with
    | inl x => exact hm x
    | inr x => exact hr.unit.trans hH)
  rw [card_univ,Fintype.card_fin] at hx
  refine (mul_le_mul_of_nonneg_right hx (hr.fee_pos _).le).trans ?_
  rw [fee,fee,edit_count,mul_pow,mul_assoc]
  exact le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end

/-! Discharge every unsplit magnetic leg by the grid contraction.
A single magnetic token is an ordinary printed word at its new unit. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open Speed.Depth.Radial.Magnetic.Word
open QFTInfra.Foundation (radius)
variable {κ J E : Type} [CommRing J] [SeminormedAddCommGroup E]
    {χ : J →+ E} {F : Frame κ} {b : Book κ}
    {L : Space J →ₗ[J] J} {D : Module.End J (κ → J)}
    {C H K a r s : ℝ} {v w : Family} {U : Item → Prop}
    {t : Leg → Spacing} {m : Leg → J}

variable [Algebra ℝ J] [Fintype κ]

theorem Changes.ticket (h : Fit F) (hc : Rate χ C a) (hr : 1 ≤ r)
    (hH : 1 ≤ H) (hm : Changes L (snap F r) m) (hh : ∀ x, ‖χ (m x)‖ ≤ H)
    (hv : Legal F.protect F.ratio.val v.2) (hu : Chains F v)
    (hw : All U (chart (snap F r) v)) :
    Ticket b L D F χ C a U (fee (H*C) a v) (b.state L D F v) :=
  ⟨_,_,(snap_smaller F hr).legal h.one hv,hu.tuned r,hw,
    hm.state b D h (snap_smaller F hr) hv,hc.retune hH hh _ _⟩

theorem Changes.token (h : Fit F) (hk : F.period ≤ K)
    (hm : Changes L (snap F 1) m) (x : Leg) (hh : ‖χ (m x)‖ * C ≤ H)
    (hx : ∃ j, v.2 j = .inl x)
    (hu : At F K v (.inl x) (.inl (replace (snap F 1) x)) → U (.inl (replace (snap F 1) x))) :
    Ticket b L D F χ C a U H (Network.Flow.Mark.token J x) := by
  let u := snap F 1 x
  let w := leaf ((x.1,u),x.2.2)
  have hw : Legal F.protect F.ratio.val w.2 := by
    intro i j hij
    exact (hij (Subsingleton.elim (α := Fin 1) i j)).elim
  refine ⟨m x,w,hw,fun _ => snap_grid F 1 x,?_,?_,?_⟩
  · intro i
    apply hu
    obtain ⟨j,hj⟩ := hx
    obtain ⟨h₁,h₂⟩ := snap_range F zero_lt_one x
    rw [one_mul] at h₁ h₂
    have h₃ := le_mul_of_one_le_left u.property.le (F.period_gt.le.trans hk)
    have hz : radius (x.1-x.1) = 0 := by rw [sub_self,Mobius.Table.radius_zero]
    refine ⟨?_,j,?_⟩
    · change radius (x.1-x.1) + F.protect * u.val ≤ band F * x.2.1.val
      rw [hz,zero_add]
      exact mul_le_mul (band_ge h) h₁ u.property.le (h.pos.le.trans (band_ge h))
    rw [hj]
    change (x.2.1.val ≤ K*u.val ∧ radius (x.1-x.1)+u.val ≤ K*u.val) ∧
      radius (x.1-x.1)+u.val ≤ K*x.2.1.val
    rw [hz,zero_add]
    exact ⟨⟨h₂.trans (mul_le_mul_of_nonneg_right hk u.property.le),h₃⟩,
      h₁.trans (le_mul_of_one_le_left x.2.1.property.le (F.period_gt.le.trans hk))⟩
  · rw [b.plain L D h hw (Tree.plain_leaf (replace (snap F 1) x))]
    change Same L (Network.Flow.Mark.token J x) (m x • ∏ _ : Fin 1, Network.Flow.Mark.token J (replace (snap F 1) x))
    rw [Fin.prod_univ_one]
    exact hm x
  · change ‖χ (m x)‖ * (C^1 * a^(∑ _ : Fin 1, (0:ℕ))) ≤ H
    simpa only [sum_const_zero,pow_zero,mul_one,pow_one] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end
