module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Definition
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Penalty

/-! The class of actions with an empty axis `b`: ferromagnetic exchange, a
nonnegative field along `a` and a concave quadratic potential of the coordinates
outside the plane of `a` and `b`, research/critical-state/work/moderate.md,
section 1. The class contains the action with pendants and is closed under
penalties which prescribe outer coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare

open LeeYang PhaseDiagram MeasureTheory
open LayerBridge.Capacity (exchange penalty Allowed allowed_penalty admit_field)
open Large.Plane (Visible place place_other place_first place_second)
open QuantumFieldTheory.SpinField.Critical.Charge

variable {I E : Type} [Fintype I] {N : ℕ+} {a b : Fin N} {hab : a ≠ b}
  {J : E → ℝ} {g : I → ℝ} {U : (I → Spin N) → ℝ}

/-- The data of an action which sees neither a field nor a potential along `b`. -/
structure Easy (hab : a ≠ b) (J : E → ℝ) (g : I → ℝ) (U : (I → Spin N) → ℝ) : Prop where
  bond : ∀ e, 0 ≤ J e
  field : ∀ i, 0 ≤ g i
  continuous : Continuous U
  visible : Visible hab U
  allowed : Allowed b U

theorem Easy.continuous_energy [Fintype E] (h : Easy hab J g U) (u v : E → I) :
    Continuous (Large.Plane.energy a u v J g U) :=
  Large.Plane.continuous_energy h.continuous

/-- The action has the empty axis `b`. -/
theorem Easy.admits [Fintype E] (h : Easy hab J g U) (u v : E → I) :
    Admits b (Large.Plane.energy a u v J g U) := by
  convert admit_field u v h.bond hab.symm g g 1 0 h.allowed using 1
  funext σ
  simp only [Large.Plane.energy, LayerBridge.Capacity.field]
  ring

omit [Fintype I] in
theorem continuous_coord (i : I) (k : Fin N) : Continuous fun σ : I → Spin N => (σ i).val k :=
  (EuclideanSpace.proj k).continuous.comp (continuous_subtypeVal.comp (continuous_apply i))

theorem continuous_penalty (a b : Fin N) (B : I → ℝ) (z : I → Fin N → ℝ) :
    Continuous (penalty b a B z) :=
  (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_finsetSum _ fun k _ =>
    ((continuous_coord i k).sub continuous_const).pow 2)).neg

theorem visible_penalty (hab : a ≠ b) (B : I → ℝ) (z : I → Fin N → ℝ) :
    Visible hab (penalty b a B z) := by
  intro σ x
  unfold penalty
  refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_)
  refine congrArg (B i * ·) (Finset.sum_congr rfl fun k hk => ?_)
  obtain ⟨hka, hk'⟩ := Finset.mem_erase.mp hk
  rw [bias, place_other hab σ x i k hka (Finset.mem_erase.mp hk').1]
  rfl

/-- Outer penalties keep the class. -/
theorem Easy.penalize (h : Easy hab J g U) {B : I → ℝ} (hB : ∀ i, 0 ≤ B i) (z : I → Fin N → ℝ) :
    Easy hab J g (fun σ => U σ + penalty b a B z σ) where
  bond := h.bond
  field := h.field
  continuous := h.continuous.add (continuous_penalty a b B z)
  visible σ x := congrArg₂ (· + ·) (h.visible σ x) (visible_penalty hab B z σ x)
  allowed := by
    obtain ⟨p, A, r, hA, ha, hu⟩ := h.allowed
    obtain ⟨q, C, w, hC, hc, hv⟩ := allowed_penalty b a hB z
    refine ⟨p + q, A + C, r + w, fun i j => add_nonneg (hA i j) (hC i j),
      fun i => by simp [ha, hc], fun σ => ?_⟩
    simp only [Pi.add_apply, hu, hv, linearField, add_mul, Finset.sum_add_distrib]
    ring

/-- The squared outer coordinates and the squared planar length add up to one. -/
theorem planar_eq (hab : a ≠ b) (s : Spin N) :
    planar a b s = 1 - ∑ k ∈ (Finset.univ.erase b).erase a, s.val k ^ 2 := by
  have h1 : ∑ k, s.val k ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq s.val
    rwa [norm_eq_of_mem_sphere s, one_pow, eq_comm] at h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩)] at h1
  rw [planar]
  linarith only [h1]

section Pendant

variable {T : Type} [Fintype T]

/-- The potential of the easy plane on the pendants. -/
def easyPlane (a b : Fin N) (s : ℝ) (σ : Vertex T → Spin N) : ℝ :=
  s * ∑ x, planar a b (σ (.inr x))

theorem easyPlane_eq (hab : a ≠ b) (s : ℝ) (σ : Vertex T → Spin N) :
    easyPlane a b s σ = 0 + penalty b a (load s) 0 σ + s * Fintype.card T := by
  simp only [easyPlane, planar_eq hab, penalty, Fintype.sum_sum_type, load, Sum.elim_inl,
    Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, bias, Pi.zero_apply, sub_zero,
    ← Finset.mul_sum]
  ring

theorem easy_pendant (hab : a ≠ b) {β s h : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s) (hh : 0 ≤ h) :
    Easy hab (strength (T := T) β) (load h) (easyPlane (T := T) a b s) where
  bond e := by cases e; exacts [hβ, zero_le_one]
  field i := by cases i; exacts [le_rfl, hh]
  continuous := by
    unfold easyPlane planar
    exact continuous_const.mul (continuous_finsetSum _ fun x _ =>
      ((continuous_coord _ a).pow 2).add ((continuous_coord _ b).pow 2))
  visible σ x := by
    simp only [easyPlane_eq hab]
    rw [visible_penalty hab]
  allowed := by
    obtain ⟨q, C, w, hC, hc, hv⟩ := allowed_penalty (I := Vertex T) (b := load s) b a
      (fun i => by cases i; exacts [le_rfl, hs]) 0
    refine ⟨q, C, w + s * Fintype.card T, hC, hc, fun σ => ?_⟩
    rw [easyPlane_eq hab, hv]
    ring

variable [AddCommGroup T]

theorem pendantAction_eq (β : ℝ) (p : Site →+ T) (a b : Fin N) (s h : ℝ) :
    pendantAction β p a b s h =
      Large.Plane.energy a source (sink p) (strength β) (load h) (easyPlane a b s) := by
  funext σ
  simp only [pendantAction, Large.Plane.energy, easyPlane, projection, Fintype.sum_sum_type, load,
    Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add, Finset.mul_sum]

/-- The action with pendants has the empty axis `b`. -/
theorem admits_pendant (hab : a ≠ b) {β s h : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s) (hh : 0 ≤ h)
    (p : Site →+ T) : Admits b (pendantAction β p a b s h) := by
  rw [pendantAction_eq]
  exact (easy_pendant hab hβ hs hh).admits _ _

theorem continuous_pendant (β : ℝ) (p : Site →+ T) (a b : Fin N) (s h : ℝ) :
    Continuous (pendantAction β p a b s h) := by
  rw [pendantAction_eq]
  refine Large.Plane.continuous_energy ?_
  unfold easyPlane planar
  exact continuous_const.mul (continuous_finsetSum _ fun x _ =>
    ((continuous_coord _ a).pow 2).add ((continuous_coord _ b).pow 2))

end Pendant

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare
end
