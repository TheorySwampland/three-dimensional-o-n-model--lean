module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.PendantRead
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Smooth

/-! The visits of the pendants satisfy the one-site bound with an absolute constant,
moderate.md, section 四. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {a b : Fin N}
  (hab : a ≠ b) (β : ℝ) (p : Site →+ T) (s h : ℝ) {g : Table (Vertex T) (Residual a b) → ℝ}

theorem integral_mag (hg : Tame g) (i : Vertex T) :
    ∫ z, g z * (pendantData β p s h hab).mag i z ∂(pendantData β p s h hab).law =
      mean (pendantAction β p a b s h) fun σ => g (outer a b σ) * (σ i).val a := by
  have hm : Measurable fun z => (pendantData β p s h hab).mag i z :=
    ((continuous_magnet i).comp (continuous_lift hab)).measurable
  refine (integral_pendantData hab β p s h
    (f := fun z => g z * (pendantData β p s h hab).mag i z) (hg.measurable.mul hm)).trans ?_
  rw [mean_shift (pendant_easing hab β p s h), mean_shift (pendant_easing hab β p s h), ← mean_magnet (visible_easing hab _)
      (continuous_easing a b _) hg i]
  exact congrArg (mean _) (funext fun σ => congrArg _ (visible_lift (visible_magnet hab i) σ))

theorem integral_two (hg : Tame g) (i : Vertex T) :
    ∫ z, g z * (pendantData β p s h hab).two i i z ∂(pendantData β p s h hab).law =
      mean (pendantAction β p a b s h) fun σ => g (outer a b σ) *
        ((σ i).val a * (σ i).val a - (σ i).val b * (σ i).val b) := by
  have hm : Measurable fun z => (pendantData β p s h hab).two i i z :=
    ((continuous_split i i).comp (continuous_lift hab)).measurable
  refine (integral_pendantData hab β p s h
    (f := fun z => g z * (pendantData β p s h hab).two i i z) (hg.measurable.mul hm)).trans ?_
  rw [mean_shift (pendant_easing hab β p s h), mean_shift (pendant_easing hab β p s h), ← mean_split (visible_easing hab _)
      (continuous_easing a b _) hg i i]
  exact congrArg (mean _) (funext fun σ => congrArg _ (visible_lift (visible_split hab i i) σ))

omit [AddCommGroup T] [Fintype T] [DecidableEq T] in
theorem tame_indicator {A : Set (Table (Vertex T) (Residual a b))} (hA : MeasurableSet A)
    {f : Table (Vertex T) (Residual a b) → ℝ} (hf : Measurable f) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ z ∈ A, Cube z → |f z| ≤ K) : Tame (A.indicator f) :=
  ⟨hf.indicator hA, K, fun z hz => by
    by_cases h : z ∈ A
    · rw [Set.indicator_of_mem h]
      exact hK z h hz
    · rw [Set.indicator_of_notMem h, abs_zero]
      exact hK0⟩

variable {β s h} (hβ : 0 ≤ β) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1)
  (e : Fin (Fintype.card T) ≃ T) {m : ℕ} (axes : Fin (m + 1) → Residual a b) {q l : ℝ}
  (ω : Fin (Fintype.card T) → Bool) (i : Fin (Fintype.card T))

local notation "V" => pendants β p s h hab e axes q l
local notation "D" => pendantData β p s h hab

theorem measurable_first : Measurable (Visit.x V i ω) :=
  (Record.measurable_adapted_look hab (Site.continuous_pendant (a := a) (b := b) β p s h)
    (continuous_axis (N := N) (Sum.inr (e i) : Vertex T) a) (Record.levels_visited hab e l (ω ∘ e.symm)
      (Site.continuous_pendant β p s h) i)).comp (continuous_lift hab).measurable

theorem measurable_second : Measurable (Visit.d V i ω) :=
  (Record.measurable_adapted_look hab (Site.continuous_pendant (a := a) (b := b) β p s h)
    (F := fun σ : Vertex T → Spin N =>
      (σ (Sum.inr (e i))).val a * (σ (Sum.inr (e i))).val (axes 0).val)
    ((continuous_axis (Sum.inr (e i) : Vertex T) a).mul
      (continuous_axis (Sum.inr (e i) : Vertex T) (axes 0).val)) (Record.levels_visited hab e l (ω ∘ e.symm)
        (Site.continuous_pendant β p s h) i)).comp (continuous_lift hab).measurable

include hβ hs hs1 hh hh1 in
theorem first_pos (z : Table (Vertex T) (Residual a b)) : 0 < Visit.x V i ω z :=
  Site.level_pos p (e i) hab _ (notMem_visited hab _ e l _ _ i i le_rfl) hβ hs hs1 hh hh1

theorem first_le_one (z : Table (Vertex T) (Residual a b)) : Visit.x V i ω z ≤ 1 :=
  (le_abs_self _).trans (Record.abs_look_le hab (Site.continuous_pendant β p s h)
    (continuous_axis (.inr (e i)) a) (fun σ => Site.abs_spin_le (σ (.inr (e i))) a) _)

theorem second_le_one (z : Table (Vertex T) (Residual a b)) : |Visit.d V i ω z| ≤ 1 :=
  Record.abs_look_le hab (Site.continuous_pendant β p s h)
    ((continuous_axis (.inr (e i)) a).mul (continuous_axis (.inr (e i)) (axes 0).val))
    (fun σ => (abs_mul _ _).trans_le (Site.product_le_one (Site.abs_spin_le (σ (.inr (e i))) a)
      (abs_nonneg _) (Site.abs_spin_le (σ (.inr (e i))) (axes 0).val))) _

/-- The predictions at the section are the predictions of the configuration. -/
theorem first_outer (σ : Vertex T → Spin N) : Visit.x V i ω (outer a b σ) =
    first β p s h (e i) hab
      (visited hab (pendantAction β p a b s h) e l (ω ∘ e.symm) σ i) σ := by
  change first β p s h (e i) hab (visited hab _ e l _ (lift hab (outer a b σ)) i) _ = _
  rw [visited_lift]
  exact known_lift hab (Record.known_look hab) σ

theorem second_outer (σ : Vertex T → Spin N) : Visit.d V i ω (outer a b σ) =
    second (axes 0).val β p s h (e i) hab
      (visited hab (pendantAction β p a b s h) e l (ω ∘ e.symm) σ i) σ := by
  change second _ β p s h (e i) hab (visited hab _ e l _ (lift hab (outer a b σ)) i) _ = _
  rw [visited_lift]
  exact known_lift hab (Record.known_look hab) σ

/-- A function of the read rows does not change with the other spins. -/
theorem knows_outer {X : Type} {f : Table (Vertex T) (Residual a b) → X}
    (hf : Knows (Visit.read V i ω) f) (σ τ : Vertex T → Spin N)
    (hst : ∀ v ∈ visited hab (pendantAction β p a b s h) e l (ω ∘ e.symm) σ i,
      spinProj a b (σ v) = spinProj a b (τ v)) : f (outer a b τ) = f (outer a b σ) := by
  refine (hf _ _ fun v hv k => ?_).symm
  change v ∈ visited hab _ e l _ (lift hab (outer a b σ)) i at hv
  rw [visited_lift] at hv
  exact congrArg (fun u : Disc a b => u.val k) (hst v hv)

theorem visit_tower {G : Table (Vertex T) (Residual a b) → ℝ} (hG : Tame G)
    (hk : Knows (Visit.read V i ω) G) :
    ∫ z, G z * Data.mag D (.inr (e i)) z ∂Data.law D = ∫ z, G z * Visit.x V i ω z ∂Data.law D := by
  obtain ⟨K, hK⟩ := hG.bounded
  refine (integral_mag hab β p s h hG _).trans (Eq.trans ?_ (integral_pendantData hab β p s h
    (f := fun z => G z * Visit.x V i ω z)
    (hG.measurable.mul (measurable_first hab p e axes ω i))).symm)
  simp only [first_outer]
  exact (Record.mean_adapted_look hab (Site.continuous_pendant β p s h)
    (continuous_axis (.inr (e i)) a) (Record.adapted_visited hab e l (ω ∘ e.symm) i)
    (Record.levels_visited hab e l (ω ∘ e.symm) (Site.continuous_pendant β p s h) i)
    (knows_outer hab p e axes ω i hk) (hG.measurable.comp (continuous_outer a b).measurable)
    fun σ => hK _ (cube_outer σ)).symm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep
end
