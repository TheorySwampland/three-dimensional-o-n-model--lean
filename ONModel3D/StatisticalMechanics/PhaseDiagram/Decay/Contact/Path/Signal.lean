module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path.Fact

/-! The centering of the reading and its mean in the field, contact.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path

open Filter MeasureTheory
open LayerBridge.Capacity (exchange)
open QuantumFieldTheory.SpinField.NonGaussian

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+}

omit [Fintype I] [DecidableEq I] in
theorem time_val (x : I) (F : Table I) {q : I → ℝ} (hq : Inside q) :
    (time x F).val q = ((1 - q x : ℝ) : ℂ) * F.val q := by
  rw [time_apply x F hq, scale]
  push_cast
  ring

/-- The centered function of the time at one site. -/
def center (N : ℕ+) (x : I) (F : Table I) : Table I :=
  time x F - (((half N : ℂ) + 2) / 2) • time x (time x F)

omit [Fintype I] [DecidableEq I] in
theorem center_val (x : I) (F : Table I) {q : I → ℝ} (hq : Inside q) :
    (center N x F).val q = (centered N (1 - q x) : ℂ) * F.val q := by
  change (time x F).val q - ((half N : ℂ) + 2) / 2 * (time x (time x F)).val q = _
  rw [time_val x F hq, time_val x (time x F) hq, time_val x F hq, centered]
  push_cast
  ring

omit [Fintype I] [DecidableEq I] in
theorem continuous_reading (N : ℕ+) (B : Finset I) : Continuous (reading N B) := by
  unfold reading centered
  fun_prop

omit [Fintype I] [DecidableEq I] in
theorem reading_bound (N : ℕ+) (B : Finset I) :
    ∃ K : ℝ, ∀ q, Inside q → |reading N B q| ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : I → ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_reading N B).continuousOn
  exact ⟨K, fun q hq => hK q ⟨hq.1, hq.2⟩⟩

variable (hN : 2 ≤ N.val) (u v : E → I) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) {i j : Fin N}
  (hij : i ≠ j) (S B : Finset I) {f : I → ℝ} (hf : ∀ x, 0 ≤ f x) (t : ℝ)

theorem load_weight : IsWeight (graph u v J hJ) (half N) ((t ^ 2 / 2 : ℝ) : ℂ) (within S f)
    (load hN u v hJ S t i f) := by
  have h := isWeight_field (graph u v J hJ) (within S f) (along i t) hN
  rwa [dot_along] at h

/-- The table of the reading applied to a table. -/
def readTable (N : ℕ+) (B : Finset I) (F : Table I) : Table I := ∑ x ∈ B, center N x F

omit [Fintype I] [DecidableEq I] in
theorem readTable_val (F : Table I) {q : I → ℝ} (hq : Inside q) :
    (readTable N B F).val q = (reading N B q : ℂ) * F.val q := by
  have h : (readTable N B F).val q = ∑ x ∈ B, (center N x F).val q := by
    simp [readTable]
  rw [h, reading, Complex.ofReal_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => center_val x F hq

theorem mass_sum {g : Bridge.Graph I E} (s : Finset I) (F : I → Table I) (P : chains g) :
    mass (∑ x ∈ s, F x) P = ∑ x ∈ s, mass (F x) P := by
  change (P.val (∑ x ∈ s, F x)).val 1 = ∑ x ∈ s, (P.val (F x)).val 1
  rw [map_sum]
  simp

theorem mass_sub {g : Bridge.Graph I E} (F G : Table I) (c : ℂ) (P : chains g) :
    mass (F - c • G) P = mass F P - c * mass G P := by
  change (P.val (F - c • G)).val 1 = (P.val F).val 1 - c * (P.val G).val 1
  rw [map_sub, map_smul]
  rfl

include hN hf in
theorem reading_mass : ∫ q, reading N B q * ratio (graph u v J hJ) i S f t q
      ∂bridge (graph u v J hJ) i S f =
    t ^ 2 / 2 * ∑ x ∈ B, (mass (load hN u v hJ S t i f)
      (link (graph u v J hJ) (pt x) (within S f) ^ 4)).re / weight (graph u v J hJ) i S f t 1 := by
  obtain ⟨K, hK⟩ := reading_bound (I := I) N B
  have h := congrArg Complex.re (bridge_mass hN (graph u v J hJ) i S hf t
    (continuous_reading N B).measurable hK (readTable N B (load hN u v hJ S t i f))
    fun q hq => readTable_val B _ hq)
  rw [Complex.ofReal_re, Complex.div_ofReal_re] at h
  rw [h, readTable, mass_sum, Complex.re_sum, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [center, mass_sub, (load_weight hN u v hJ S t).first x, Complex.re_ofReal_mul]
  ring

include hN hf in
/-- The reading is centered. -/
theorem reading_zero : ∫ q, reading N B q ∂bridge (graph u v J hJ) i S f = 0 := by
  have h := reading_mass hN u v hJ (i := i) S B hf 0
  rw [zero_pow two_ne_zero, zero_div, zero_mul] at h
  rw [← h]
  exact integral_congr_ae ((ratio_zero S (graph u v J hJ) i f).mono fun q hq => by
    simp only [hq, mul_one])

include hN hij hf in
/-- The signal of the reading in the field. -/
theorem reading_signal (ht : 0 < t) :
    ∫ q, reading N B q * ratio (graph u v J hJ) i S f t q ∂bridge (graph u v J hJ) i S f =
      t ^ 2 / 2 * ∑ x ∈ B, (t / √2)⁻¹ ^ 4 *
        charged (gibbs (N := N) (exchange u v J)) i j S f 4 t x := by
  rw [reading_mass hN u v hJ S B hf t]
  refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
  have h2 : (t / √2) ≠ 0 := by positivity
  rw [charged_eq hN u v hJ hij]
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path
end
