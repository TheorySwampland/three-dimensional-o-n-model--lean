module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Action
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.HiddenSign
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The action with pendants as a spin system with the hidden sign of the empty axis,
and the positivity of the conditional two-point function of the hidden signs,
research/critical-state/work/moderate.md, section 1, item 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare

open LeeYang MeasureTheory PhaseDiagram
open Large.Sign (Model View view views flip average Blind views_flip average_mul average_hidden
  hidden second second_nonneg blind_average average_pos)
open scoped InnerProductSpace

section General

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {b : Fin N}

/-- The part of the action which does not read the hidden signs. -/
def clear (M : Model I E b) (σ : I → Spin N) : ℝ :=
  ∑ e, ⟪view b (σ (M.source e)), M.matrix e (view b (σ (M.target e)))⟫_ℝ +
    ∑ i, M.potential i (view b (σ i))

omit [DecidableEq I] in
theorem blind_clear (M : Model I E b) : Blind b (clear M) := fun ε σ => by
  have h (i : I) : view b (flip b ε σ i) = view b (σ i) := congrFun (views_flip ε σ) i
  simp only [clear, h]

theorem action_clear (M : Model I E b) (σ : I → Spin N) :
    M.action σ = clear M σ + Large.Sign.energy M.table (hidden b σ) := by
  rw [M.energy_table, Model.action, clear, Finset.sum_add_distrib]
  simp only [Large.Sign.hidden]
  ring

/-- The two-point function of the hidden signs is nonnegative for fixed absolute values. -/
theorem average_hidden_nonneg (M : Model I E b) (i j : I) (σ : I → Spin N) :
    0 ≤ average b (fun σ => (σ i).val b * (σ j).val b * Real.exp (M.action σ)) σ := by
  have h1 : (fun σ : I → Spin N => (σ i).val b * (σ j).val b * Real.exp (M.action σ)) = fun σ =>
      Real.exp (clear M σ) * (hidden b σ i * (hidden b σ j *
        Real.exp (Large.Sign.energy M.table (hidden b σ)))) := by
    funext σ
    rw [action_clear, Real.exp_add]
    simp only [Large.Sign.hidden]
    ring
  rw [h1, average_mul (fun ε σ => congrArg Real.exp (blind_clear M ε σ)),
    average_hidden fun y => y i * (y j * Real.exp (Large.Sign.energy M.table y))]
  exact mul_nonneg (Real.exp_pos _).le (second_nonneg M.table_nonneg i j _)

theorem hidden_pair_nonneg (M : Model I E b) (i j : I) (σ : I → Spin N) :
    0 ≤ Large.Sign.pair b M.action i j σ := by
  have h : 0 ≤ ∑ ε : I → ℤˣ, (flip b ε σ i).val b * (flip b ε σ j).val b *
      Real.exp (M.action (flip b ε σ)) :=
    nonneg_of_mul_nonneg_right (average_hidden_nonneg M i j σ)
      (inv_pos.mpr Large.Sign.card_pos)
  exact div_nonneg h (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

end General

section Pendant

variable {N : ℕ+} {a b : Fin N}

/-- A linear field along `a` and a quadratic penalty on the coordinates outside the plane. -/
def cap (hab : a ≠ b) (h s : ℝ) (z : View b) : ℝ :=
  h * z ⟨a, hab⟩ - s * ∑ k ∈ Finset.univ.erase ⟨a, hab⟩, z k ^ 2

theorem cap_view (hab : a ≠ b) (h s : ℝ) (t : Spin N) :
    cap hab h s (view b t) = h * t.val a + s * planar a b t - s := by
  have h1 : ∑ k ∈ (Finset.univ.erase b).erase a, t.val k ^ 2 =
      ∑ k ∈ Finset.univ.erase (⟨a, hab⟩ : {k : Fin N // k ≠ b}), view b t k ^ 2 := by
    refine Finset.sum_bij' (fun k hk => ⟨k, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1⟩)
      (fun k _ => k.val) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hk).1 (congrArg Subtype.val h),
        Finset.mem_univ _⟩
    · intro k hk
      exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hk).1 (Subtype.ext h),
        Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
  have h2 : view b t ⟨a, hab⟩ = t.val a := rfl
  rw [planar_eq hab, h1, cap, h2]
  ring

theorem cap_contDiff (hab : a ≠ b) (h s : ℝ) : ContDiff ℝ 2 (cap hab h s) := by
  have hk (k : {k : Fin N // k ≠ b}) : ContDiff ℝ 2 fun z : View b => z k :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  exact (contDiff_const.mul (hk _)).sub (contDiff_const.mul (ContDiff.sum fun k _ => (hk k).pow 2))

theorem cap_concave (hab : a ≠ b) (h : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ConcaveOn ℝ (Metric.closedBall 0 1) (cap hab h s) := by
  refine ⟨convex_closedBall _ _, fun x _ y _ α γ hα hγ h1 => ?_⟩
  have h2 : ∑ k ∈ Finset.univ.erase (⟨a, hab⟩ : {k : Fin N // k ≠ b}), (α * x k + γ * y k) ^ 2 ≤
      α * ∑ k ∈ Finset.univ.erase (⟨a, hab⟩ : {k : Fin N // k ≠ b}), x k ^ 2 +
        γ * ∑ k ∈ Finset.univ.erase (⟨a, hab⟩ : {k : Fin N // k ≠ b}), y k ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have h3 : α * x k ^ 2 + γ * y k ^ 2 - (α * x k + γ * y k) ^ 2 = α * γ * (x k - y k) ^ 2 := by
      have : γ = 1 - α := by linarith only [h1]
      rw [this]
      ring
    linarith only [h3, mul_nonneg (mul_nonneg hα hγ) (sq_nonneg (x k - y k))]
  have h3 := mul_le_mul_of_nonneg_left h2 hs
  simp only [cap, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  linarith only [h3]

variable {T : Type} [AddCommGroup T] [Fintype T]

/-- The action with pendants, seen with the hidden sign of the empty axis. -/
def pendantModel (hab : a ≠ b) {β s : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s) (h : ℝ) (p : Site →+ T)
    (hp : ∀ k, p (Pi.single k 1) ≠ 0) : Model (Vertex T) (Bond T) b where
  source := source
  target := sink p
  loopless e := by
    cases e with
    | inl e =>
      intro h
      exact hp e.2 (left_eq_add.mp (Sum.inl_injective h))
    | inr x => exact Sum.inl_ne_inr
  coupling := strength β
  matrix e := strength β e • ContinuousLinearMap.id ℝ (View b)
  norm_matrix_le e := by
    have h0 : 0 ≤ strength β e := by cases e; exacts [hβ, zero_le_one]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    exact mul_le_of_le_one_right h0 ContinuousLinearMap.norm_id_le
  potential i := cap hab (load h i) (load s i)
  domain _ := Set.univ
  isOpen_domain _ := isOpen_univ
  ball_subset _ := Set.subset_univ _
  smooth i := (cap_contDiff hab _ _).contDiffOn
  concave i := cap_concave hab _ (by cases i; exacts [le_rfl, hs])

theorem inner_view (b : Fin N) (s t : Spin N) :
    ⟪s.val, t.val⟫_ℝ = ⟪view b s, view b t⟫_ℝ + s.val b * t.val b := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, view]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ b), mul_comm (s.val b)]
  refine congrArg (· + _) (Finset.sum_subtype _ (fun k => ?_) fun k => t.val k * s.val k)
  simp

theorem action_pendantModel (hab : a ≠ b) {β s : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s) (h : ℝ)
    (p : Site →+ T) (hp : ∀ k, p (Pi.single k 1) ≠ 0) (σ : Vertex T → Spin N) :
    (pendantModel hab hβ hs h p hp).action σ =
      pendantAction β p a b s h σ + -(s * Fintype.card T) := by
  have h1 (e : Bond T) : strength β e * ⟪(σ (source e)).val, (σ (sink p e)).val⟫_ℝ =
      ⟪view b (σ (source e)), (strength β e • ContinuousLinearMap.id ℝ (View b))
        (view b (σ (sink p e)))⟫_ℝ +
          strength β e * ((σ (source e)).val b * (σ (sink p e)).val b) := by
    rw [inner_view b, smul_apply, real_inner_smul_right]
    simp only [ContinuousLinearMap.id_apply]
    ring
  rw [pendantAction, LayerBridge.Capacity.exchange, Finset.sum_congr rfl fun e _ => h1 e,
    Model.action]
  change _ + ∑ i, cap hab (load h i) (load s i) (view b (σ i)) = _
  simp only [cap_view, Fintype.sum_sum_type, load, Sum.elim_inl, Sum.elim_inr, zero_mul,
    Finset.sum_const_zero, zero_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [pendantModel]
  ring

end Pendant

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare
end
