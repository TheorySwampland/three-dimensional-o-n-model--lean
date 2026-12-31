module

public import UniqueCFT.Analysis.Rigidity.Ward.BoundaryControl

/-! Contact is additive in the label at a fixed slot. This allows the
neutral and magnetic parts to use expansions with different resonances. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed

open Filter MeasureTheory
open UniqueCFT.Rigidity
open UniqueCFT.Rigidity.Ward (Position Contact ShellTest slot twist jump boundary nearby shell
  extendSlots annulusFlux annulusFlux_rewrite radial_weight_integrable)
open UniqueCFT.Rigidity.Profile (Cutoff place extend)
open scoped Topology Matrix
open Metric

variable {ι E V : Type*} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {T : Set (Profile.Config ι)}
    {χ : Position → ℝ} {R r : ℝ} {D S : E →L[ℝ] E} {J : ℝ → E →L[ℝ] E}
    {G : Ward.Kernel ι E V} {K : Ward.Kernel (Option ι) E V} {w : E} {v : ι → E} {i : ι}

structure RegularContact (T : Set (Profile.Config ι)) (χ : Position → ℝ) (r : ℝ)
    (D S : E →L[ℝ] E) (J : ℝ → E →L[ℝ] E) (G : Ward.Kernel ι E V)
    (K : Ward.Kernel (Option ι) E V) (w : E) (v : ι → E) (i : ι) : Prop where
  equation : Contact T χ r D S J G K w v i
  regular : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ T,
    ContinuousOn (nearby K w v i x) {z | 0 < ‖z‖ ∧ ‖z‖ < ε}

theorem regular_contact {α : Type*} [Fintype α] {W : α → Type*}
    [∀ a, NormedAddCommGroup (W a)] [∀ a, NormedSpace ℝ (W a)]
    {L : ∀ a, Profile.Config ι → W a →L[ℝ] V} {Z : ∀ a, Position → W a}
    (h : Ward.LocalExpansion T (nearby K w v i) L Z) (hc : Contact T χ r D S J G K w v i) :
    RegularContact T χ r D S J G K w v i := by
  obtain ⟨ε,_,he,_,hb⟩ := h.local_bound
  exact ⟨hc,ε,he,fun x hx => (hb x hx).1⟩

private theorem rings (h : RegularContact T χ r D S J G K w v i)
    (hr : r ∈ Set.Ioo 0 1) (A : Set Position) (ha : IsCompact A) (hz : 0 ∉ A) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ T,
      ContinuousOn (fun z => nearby K w v i x (r^n • z)) A := by
  obtain ⟨ε,he,hb⟩ := h.regular
  obtain ⟨M,hM⟩ := ha.exists_bound_of_continuousOn continuousOn_id
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2).mul_const M
  rw [zero_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds he)] with n hn x hx
  refine (hb x hx).comp (show Continuous (fun z : Position => r^n • z) by fun_prop).continuousOn ?_
  intro z h
  have hp := pow_pos hr.1 n
  change 0 < ‖r^n • z‖ ∧ ‖r^n • z‖ < ε
  rw [norm_smul_of_nonneg hp.le]
  exact ⟨mul_pos hp (norm_pos_iff.mpr fun e => hz (e ▸ h)),
    (mul_le_mul_of_nonneg_left (hM z h) hp.le).trans_lt hn⟩

private theorem slot_add (hg : ∀ x ∈ T, Ward.Slots G x) (x : Profile.Config ι) (hx : x ∈ T)
    (X : E →L[ℝ] E) {v₁ v₂ : E} (hv : v i = v₁ + v₂) :
    G x (slot X v i) = G x (slot X (Function.update v i v₁) i) +
      G x (slot X (Function.update v i v₂) i) := by
  simp only [slot,hv,Function.update_self,Function.update_idem,map_add,(hg x hx).add]

private theorem nearby_add (hk : ∀ x, Ward.Slots K x) {v₁ v₂ : E} (hv : v i = v₁ + v₂)
    (x : Profile.Config ι) (z : Position) :
    nearby K w v i x z = nearby K w (Function.update v i v₁) i x z +
      nearby K w (Function.update v i v₂) i x z := by
  have he (y : E) : extendSlots (Function.update v i y) w =
      Function.update (extendSlots v w) (some i) y := by
    funext j
    cases j with
    | none => simp
    | some j =>
      by_cases h : j = i <;> simp [h]
  have h₁ : extendSlots v w = Function.update (extendSlots v w) (some i) (v₁ + v₂) := by
    rw [← hv,← he,Function.update_eq_self]
  unfold nearby
  rw [he,he,show K (extend x (place x i + z)) (extendSlots v w) = _ from
    congrArg (K (extend x (place x i + z))) h₁,(hk _).add]

set_option maxHeartbeats 600000 in
theorem contact_add (hχ : Cutoff χ R) (hχ' : Ward.RadialTest χ) (hr : r ∈ Set.Ioo 0 1)
    (hg : ∀ x ∈ T, Ward.Slots G x) (hk : ∀ x, Ward.Slots K x)
    {v₁ v₂ : E} (hv : v i = v₁ + v₂)
    (h₁ : RegularContact T χ r D S J G K w (Function.update v i v₁) i)
    (h₂ : RegularContact T χ r D S J G K w (Function.update v i v₂) i) :
    Contact T χ r D S J G K w v i := by
  constructor
  · refine (h₁.equation.value.add h₂.equation.value hr.1.le).eventuallyEq hr.1.le ?_
    have hs := ShellTest.step hχ hr.1
    filter_upwards [rings h₁ hr _ hs.compact.isCompact hs.away,
      rings h₂ hr _ hs.compact.isCompact hs.away] with n h₁' h₂' x hx
    simp only [Pi.add_apply,jump,shell,slot_add hg x hx _ hv,nearby_add hk hv,smul_add]
    rw [integral_add (hs.integrable (h₁' x hx)) (hs.integrable (h₂' x hx)),smul_add]
    abel
  intro Y
  refine ((h₁.equation.flux Y).add (h₂.equation.flux Y) hr.1.le).eventuallyEq hr.1.le ?_
  let A := {z : Position | ‖z‖ ∈ Set.Icc 1 R}
  have ha : IsCompact A :=
    (isCompact_closedBall (0:Position) R).of_isClosed_subset (isClosed_Icc.preimage continuous_norm)
      (fun _ hz => mem_closedBall_zero_iff.mpr hz.2)
  have hz : 0 ∉ A := fun h => one_pos.not_ge (h.1.trans_eq norm_zero)
  filter_upwards [rings h₁ hr A ha hz,rings h₂ hr A ha hz] with n h₁' h₂' x hx
  have hu : Continuous fun z => Y.scale (place x i) - r^n * (Y.b ⬝ᵥ z) :=
    continuous_const.sub (continuous_const.mul (continuous_const.dotProduct continuous_id'))
  have hF : annulusFlux Y χ (r^n) K w x v i =
      annulusFlux Y χ (r^n) K w x (Function.update v i v₁) i +
      annulusFlux Y χ (r^n) K w x (Function.update v i v₂) i := by
    have hs (z) := nearby_add (w := w) hk hv x (r^n • z)
    unfold nearby at hs
    simp only [annulusFlux_rewrite Y hχ hχ' (pow_pos hr.1 n),hs,smul_add]
    have he := integral_add (radial_weight_integrable hχ (h₁' x hx) hu)
      (radial_weight_integrable hχ (h₂' x hx) hu)
    unfold nearby at he
    rw [he,smul_add,neg_add]
  simp only [Pi.add_apply,boundary,hF,slot_add hg x hx _ hv,smul_add]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed
end
