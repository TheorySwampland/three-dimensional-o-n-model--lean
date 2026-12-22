module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Positive

/-!
# The one-visit coefficient of the ordinary arm

The two limits in `xy-threshold/fusion.md` are ordered. For each fixed
sink the free boxes are exhausted first. The sink then escapes every
finite set. The function called `P` in `non-gaussianity/ratio/arm.md` is
called `A` in `xy-threshold/dormant/residence.md`.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open scoped InnerProductSpace Topology

/-- The real three-site reading with the double charge at `x`. -/
def visitMoment (μ : ProbabilityMeasure (SpinConfiguration 2)) (x b : Site) : ℝ :=
  ∫ σ, XY.re (point (σ x) ^ 2 / (point (σ 0) * point (σ b))) ∂μ.toMeasure

/-- The asymptotic coefficient of the charge `2x - 0`. This is a limit
predicate, so using it requires a proof of convergence. -/
def IsVisit (β : ℝ) (P : Site → ℝ) : Prop :=
  ∀ x, Tendsto (fun b => visitMoment (freeState β) x b / spinTwoPoint (freeState β) b)
    cofinite (𝓝 (P x))

variable {β : ℝ} {Λ : Finset Site} {P Q : Site → ℝ}

theorem IsVisit.unique (hp : IsVisit β P) (hq : IsVisit β Q) : P = Q :=
  funext fun x => tendsto_nhds_unique (hp x) (hq x)

theorem visitMoment_zero (μ : ProbabilityMeasure (SpinConfiguration 2)) (b : Site) :
    visitMoment μ 0 b = spinTwoPoint μ b := by
  unfold visitMoment spinTwoPoint
  apply integral_congr_ae
  filter_upwards with σ
  rw [inner_eq, sq, mul_div_mul_left_eq_div]

theorem IsVisit.root (hp : IsVisit β P) (hβ : 0 < β) : P 0 = 1 := by
  refine tendsto_nhds_unique (hp 0) (tendsto_const_nhds.congr' ?_)
  filter_upwards with b
  rw [visitMoment_zero, div_self (spinTwoPoint_pos hβ b).ne']

/-- Conjugating the whole character preserves its real part. This
matches the convention for the two positive labels in `pairResponse`. -/
theorem visitMoment_charge (μ : ProbabilityMeasure (SpinConfiguration 2))
    (a b x : ↥Λ) (ha : a.val = 0) :
    visitMoment μ x.val b.val =
      (moment μ (evaluation a * evaluation b / evaluation x ^ 2)).re := by
  rw [visitMoment, ← readings_charge_one, readings]
  apply integral_congr_ae
  filter_upwards with σ
  change XY.re _ = XY.re (evaluation a (fun i => point (σ i.val)) *
    evaluation b (fun i => point (σ i.val)) /
    (evaluation x ^ 2) (fun i => point (σ i.val)) * 1)
  rw [mul_one, ContinuousMonoidHom.pow_apply]
  change XY.re _ = XY.re (point (σ a.val) * point (σ b.val) / point (σ x.val) ^ 2)
  rw [ha, ← inv_div, XY.re, Circle.coe_inv_eq_conj, Complex.conj_re]
  rfl

theorem freeGraph_visitMoment (hβ : 0 ≤ β) (a b x : ↥Λ) (ha : a.val = 0) :
    pairResponse (freeGraph hβ Λ) 1 a b x = visitMoment (freeLaw β Λ) x.val b.val := by
  rw [freeGraph_pairResponse, visitMoment_charge _ a _ _ ha]

theorem continuous_visitMoment (x b : Site) : Continuous fun μ => visitMoment μ x b := by
  let S : Finset Site := {0,b,x}
  let a : ↥S := ⟨0,by simp [S]⟩
  let y : ↥S := ⟨b,by simp [S]⟩
  let z : ↥S := ⟨x,by simp [S]⟩
  exact (continuous_moment_re (evaluation a * evaluation y / evaluation z ^ 2)).congr
    fun μ => (visitMoment_charge μ a y z rfl).symm

/-- Unit radii on the finite free graph, extended by zero until all
three marked sites have entered the volume. -/
def freePairResponse (hβ : 0 ≤ β) (Λ : Finset Site) (x b : Site) : ℝ :=
  if h : (0 : Site) ∈ Λ ∧ b ∈ Λ ∧ x ∈ Λ then
    pairResponse (freeGraph hβ Λ) 1 ⟨0,h.1⟩ ⟨b,h.2.1⟩ ⟨x,h.2.2⟩
  else 0

theorem freePairResponse_of_mem (hβ : 0 ≤ β) {x b : Site}
    (h0 : (0 : Site) ∈ Λ) (hb : b ∈ Λ) (hx : x ∈ Λ) :
    freePairResponse hβ Λ x b = visitMoment (freeLaw β Λ) x b := by
  rw [freePairResponse, dite_eq_left ⟨h0,hb,hx⟩, freeGraph_visitMoment hβ _ _ _ rfl]

variable {ι : Type*} {l : Filter ι} {Ω : ι → Finset Site}

theorem tendsto_freePairResponse (hβ : 0 ≤ β)
    (hΩ : ∀ S : Finset Site, ∀ᶠ i in l, S ⊆ Ω i) (x b : Site) :
    Tendsto (fun i => freePairResponse hβ (Ω i) x b) l (𝓝 (visitMoment (freeState β) x b)) := by
  refine (((continuous_visitMoment x b).tendsto _).comp (tendsto_freeLaw hβ hΩ)).congr' ?_
  filter_upwards [hΩ {0,b,x}] with i hi
  exact (freePairResponse_of_mem hβ (x := x) (b := b) (hi (by simp))
    (hi (by simp)) (hi (by simp))).symm

/-- Normalization uses the same finite graph and the same sink. -/
theorem tendsto_visitRatio (hβ : 0 < β)
    (hΩ : ∀ S : Finset Site, ∀ᶠ i in l, S ⊆ Ω i) (x b : Site) :
    Tendsto (fun i => freePairResponse hβ.le (Ω i) x b / freeResponse hβ.le (Ω i) 0 b)
      l (𝓝 (visitMoment (freeState β) x b / spinTwoPoint (freeState β) b)) := by
  have ht := tendsto_freeResponse hβ.le hΩ 0 b
  rw [sub_zero] at ht
  exact (tendsto_freePairResponse hβ.le hΩ x b).div ht (spinTwoPoint_pos hβ b).ne'

theorem visitMoment_nonneg (hβ : 0 ≤ β) (x b : Site) :
    0 ≤ visitMoment (freeState β) x b := by
  refine ge_of_tendsto (tendsto_freePairResponse hβ eventually_subset_box x b) ?_
  filter_upwards with r
  unfold freePairResponse
  split
  · exact pairResponse_nonneg _ zero_le_one _ _ _
  · exact le_rfl

theorem IsVisit.nonneg (hp : IsVisit β P) (hβ : 0 < β) (x : Site) : 0 ≤ P x :=
  ge_of_tendsto (hp x) (Eventually.of_forall fun b =>
    div_nonneg (visitMoment_nonneg hβ.le x b) (spinTwoPoint_pos hβ b).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm
end
