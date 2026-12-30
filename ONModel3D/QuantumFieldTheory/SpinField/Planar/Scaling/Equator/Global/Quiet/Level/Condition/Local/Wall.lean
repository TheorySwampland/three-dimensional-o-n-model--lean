module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Average.Walk
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Ring

/-! The conditional mean of one spin given everything outside a set of
sites predicts the spin against every outside test. This holds for the
Gibbs law of any finite graph, with a second set of spins held fixed. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Capacity
open NonGaussian.Bridge NonGaussian.Bridge.Prediction
open scoped InnerProductSpace
open Equator.Window (Prediction.Test Prediction.gap Prediction.frame)
open Equator.Window.Bridge (Channel hidden integral_hidden)

section General

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : NonGaussian.Bridge.Graph I E) {D U : Finset I} (ξ : I → Spin 2)

private theorem finite_prior (I : Type) [Fintype I] : SFinite (LeeYang.prior I 2) :=
  have : IsProbabilityMeasure (LeeYang.prior I 2) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : I => sphereLaw 2))
  @instSFiniteOfSigmaFinite _ _ _ inferInstance

private theorem splice_twice (h : ∀ i ∈ U, i ∉ D) (η τ : I → Spin 2) :
    splice D (splice Uᶜ τ η) ξ = splice Uᶜ τ (splice D η ξ) := by
  funext i
  by_cases hi : i ∈ U
  · simp [splice,hi,h i hi]
  · simp [splice,hi]

/-- Integrate the sites of U first, with their actual conditional weight. -/
private theorem refresh (h : ∀ i ∈ U, i ∉ D) {F : (I → Spin 2) → ℝ} (hF : Measurable F)
    {B : ℝ} (hb : ∀ η, |F η| ≤ B) :
    (∫ η, F η * density g 1 (splice D η ξ) ∂LeeYang.prior I 2) =
      ∫ η, ∫ τ, F (splice Uᶜ τ η) * density g 1 (splice Uᶜ τ (splice D η ξ))
        ∂LeeYang.prior I 2 ∂LeeYang.prior I 2 := by
  have := finite_prior I
  have hp : MeasurePreserving (fun p : (I → Spin 2) × (I → Spin 2) => splice Uᶜ p.2 p.1)
      ((LeeYang.prior I 2).prod (LeeYang.prior I 2)) (LeeYang.prior I 2) :=
    measurePreserving_snd.comp (splice_preserving Uᶜ)
  have hc : Continuous fun η => density g 1 (splice D η ξ) :=
    (density_one g).comp ((continuous_splice D).comp (continuous_id.prodMk continuous_const))
  have hi : Integrable (fun η => F η * density g 1 (splice D η ξ)) (LeeYang.prior I 2) :=
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _)).bdd_mul hF.aestronglyMeasurable
      (Filter.Eventually.of_forall fun η => (Real.norm_eq_abs _).trans_le (hb η))
  have hh := integral_map (f := fun η => F η * density g 1 (splice D η ξ)) hp.aemeasurable
    (hF.mul hc.measurable).aestronglyMeasurable
  have hj := hp.integrable_comp_of_integrable hi
  simp only [Function.comp_def] at hj
  rw [hp.map_eq,integral_prod _ hj] at hh
  rw [hh]
  simp only [splice_twice ξ h]

private theorem mean_congr (F : (I → Spin 2) → ℝ) {ζ ζ' : I → Spin 2}
    (hf : ∀ η, F (splice Uᶜ η ζ) = F (splice Uᶜ η ζ'))
    (he : ∀ e, g.coupling e = 0 ∨ (g.left e ∉ U ∧ g.right e ∉ U) ∨
      ((g.left e ∈ U ∨ ζ (g.left e) = ζ' (g.left e)) ∧
        (g.right e ∈ U ∨ ζ (g.right e) = ζ' (g.right e)))) :
    fixedMean g Uᶜ ζ F = fixedMean g Uᶜ ζ' F := by
  let c (e : E) : ℝ := if g.left e ∉ U ∧ g.right e ∉ U then
    g.weaken 1 e * (⟪(ζ (g.left e)).val,(ζ (g.right e)).val⟫_ℝ -
      ⟪(ζ' (g.left e)).val,(ζ' (g.right e)).val⟫_ℝ) else 0
  have hd (η : I → Spin 2) : density g 1 (splice Uᶜ η ζ) =
      Real.exp (∑ e, c e) * density g 1 (splice Uᶜ η ζ') := by
    rw [density,density,← Real.exp_add,← Finset.sum_add_distrib]
    refine congrArg Real.exp (Finset.sum_congr rfl fun e _ => ?_)
    have hs {i : I} (hi : i ∈ U ∨ ζ i = ζ' i) : splice Uᶜ η ζ i = splice Uᶜ η ζ' i := by
      by_cases hu : i ∈ U
      · simp [splice,hu]
      · simp [splice,hu,hi.resolve_left hu]
    by_cases hn : g.left e ∉ U ∧ g.right e ∉ U
    · simp only [c,ite_eq_left hn,splice,Finset.mem_compl,hn.1,hn.2,not_false_eq_true,ite_true]
      ring
    simp only [c,ite_eq_right hn,zero_add]
    rcases he e with h|h|⟨hl,hr⟩
    · simp [Graph.weaken,h]
    · exact (hn h).elim
    · rw [hs hl,hs hr]
  have hm (G G' : (I → Spin 2) → ℝ) (h : ∀ η, G (splice Uᶜ η ζ) = G' (splice Uᶜ η ζ')) :
      (∫ η, G (splice Uᶜ η ζ) * density g 1 (splice Uᶜ η ζ) ∂LeeYang.prior I 2) =
        Real.exp (∑ e, c e) *
          ∫ η, G' (splice Uᶜ η ζ') * density g 1 (splice Uᶜ η ζ') ∂LeeYang.prior I 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun η => ?_)
    dsimp only
    rw [h,hd]
    ring
  have h₁ := hm F F hf
  have h₂ := hm 1 1 fun _ => rfl
  simp only [Pi.one_apply,one_mul] at h₂
  rw [fixedMean,fixedMean,fixedMoment,fixedMoment,fixedVacuum,fixedVacuum,h₁,h₂,
    mul_div_mul_left _ _ (Real.exp_pos _).ne']

private theorem mean_cont {F : (I → Spin 2) → ℝ} (hF : Continuous F) :
    Continuous fun ζ => fixedMean g Uᶜ ζ F := by
  have hm : Continuous fun ζ => fixedMoment g Uᶜ ζ F := by
    apply continuousOn_univ.mp
    refine continuousOn_integral_of_compact_support (μ := LeeYang.prior I 2)
      (f := fun (ζ : I → Spin 2) η => F (splice Uᶜ η ζ) * density g 1 (splice Uᶜ η ζ))
      isCompact_univ ?_ fun _ z _ hz => (hz (Set.mem_univ z)).elim
    have hp := (continuous_splice Uᶜ).comp (continuous_swap (X := I → Spin 2) (Y := I → Spin 2))
    exact ((hF.comp hp).mul ((density_one g).comp hp)).continuousOn
  exact hm.div ((fixed_cont g Uᶜ).comp (continuous_id.prodMk continuous_const))
    fun ζ => (fixed_pos g Uᶜ ζ 1).ne'

/-- A reading that ignores the sites of U sees the spin only through its
conditional mean. -/
theorem predict (h : ∀ i ∈ U, i ∉ D) {F Y : (I → Spin 2) → ℝ} (hF : Continuous F)
    (hY : Measurable Y) {B : ℝ} (hb : ∀ η, |Y η| ≤ B)
    (hu : ∀ η τ, Y (splice Uᶜ τ η) = Y η) :
    (∫ η, F (splice D η ξ) * Y η ∂(hidden g D ξ).toMeasure) =
      ∫ η, fixedMean g Uᶜ (splice D η ξ) F * Y η ∂(hidden g D ξ).toMeasure := by
  have hs : Continuous fun η => splice D η ξ :=
    (continuous_splice D).comp (continuous_id.prodMk continuous_const)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  have hc := mean_cont g (U := U) hF
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hv (η τ) : fixedMean g Uᶜ (splice Uᶜ τ (splice D η ξ)) F = fixedMean g Uᶜ (splice D η ξ) F := by
    unfold fixedMean fixedMoment fixedVacuum
    have he (θ ζ : I → Spin 2) : splice Uᶜ θ (splice Uᶜ τ ζ) = splice Uᶜ θ ζ := by
      funext i
      by_cases hi : i ∈ U <;> simp [splice,hi]
    simp only [he]
  have hB (X : (I → Spin 2) → ℝ) (K : ℝ) (hX : ∀ η, ‖X η‖ ≤ K) (η) : |X η * Y η| ≤ K * B := by
    rw [abs_mul]
    exact mul_le_mul (hX η) (hb η) (abs_nonneg _) ((norm_nonneg _).trans (hX η))
  rw [integral_hidden,integral_hidden]
  congr 1
  rw [refresh g ξ h (F := fun η => F (splice D η ξ) * Y η) ((hF.comp hs).measurable.mul hY) (B := C * B)
      (hB (fun η => F (splice D η ξ)) C fun η => hC _ (Set.mem_univ _)),
    refresh g ξ h (F := fun η => fixedMean g Uᶜ (splice D η ξ) F * Y η)
      ((hc.comp hs).measurable.mul hY) (B := M * B)
      (hB (fun η => fixedMean g Uᶜ (splice D η ξ) F) M fun η => hM _ (Set.mem_univ _))]
  refine integral_congr_ae (.of_forall fun η => ?_)
  dsimp only
  simp only [hu,splice_twice ξ h,hv]
  have hz := (fixed_pos g Uᶜ (splice D η ξ) 1).ne'
  have h₁ : (∫ τ, F (splice Uᶜ τ (splice D η ξ)) * Y η * density g 1 (splice Uᶜ τ (splice D η ξ))
      ∂LeeYang.prior I 2) = Y η * fixedMoment g Uᶜ (splice D η ξ) F := by
    rw [fixedMoment,← integral_const_mul]
    exact integral_congr_ae (.of_forall fun τ => by dsimp only; ring)
  have h₂ : (∫ τ, fixedMean g Uᶜ (splice D η ξ) F * Y η * density g 1 (splice Uᶜ τ (splice D η ξ))
      ∂LeeYang.prior I 2) = fixedMean g Uᶜ (splice D η ξ) F * Y η * fixedVacuum g Uᶜ (splice D η ξ) 1 := by
    rw [fixedVacuum,← integral_const_mul]
  rw [h₁,h₂,fixedMean]
  field_simp

end General

variable {E ι : Type} [Fintype E] [Fintype ι] {Λ : Finset Site}
    (g : NonGaussian.Bridge.Graph ↥Λ E) (A : Channel ↥Λ ι) {D U : Finset ↥Λ} (ξ : Pattern 2 Λ)
    {G : ℕ → ℝ} {x : ↥Λ} {r : ℕ}

/-- A uniform bound for the conditional mean over all outside spins is a
wall in the sense of the local prediction. -/
theorem wall (h : ∀ i ∈ U, i ∉ D) (hu : ∀ y : ↥Λ, y ∈ U → Prediction.gap x.val y.val ≤ r)
    (he : ∀ e, g.coupling e = 0 ∨ (g.left e ∉ U ∧ g.right e ∉ U) ∨
      ((g.left e ∈ D ∨ Prediction.gap x.val (g.left e).val ≤ r+1) ∧
        (g.right e ∈ D ∨ Prediction.gap x.val (g.right e).val ≤ r+1)))
    (hb : ∀ ζ c, |fixedMean g Uᶜ ζ (coord c x)| ≤ G r) :
    (Prediction.frame A D ξ).Wall (hidden g D ξ).toMeasure G x r := by
  intro c
  have hs : Continuous fun η => splice D η ξ :=
    (continuous_splice D).comp (continuous_id.prodMk continuous_const)
  refine ⟨fun η => fixedMean g Uᶜ (splice D η ξ) (coord c x),⟨?_,fun η => hb _ c⟩,?_,?_⟩
  · exact ((mean_cont g (coord_cont c x)).comp hs).measurable
  · intro σ τ hh
    have hn {z : ↥Λ} (hz : z ∈ D ∨ Prediction.gap x.val z.val ≤ r+1) :
        splice D σ ξ z = splice D τ ξ z := by
      by_cases hd : z ∈ D
      · simp [splice,hd]
      · have hs : σ z = τ z := hh z (hz.resolve_left hd)
        simpa [splice,hd] using hs
    refine mean_congr g _ (fun η => ?_) fun e => ?_
    · by_cases hx : x ∈ U
      · simp [coord,splice,hx]
      · have hz := hn (z := x) (.inr (by rw [Equator.Window.Prediction.gap_self]; omega))
        simp only [coord,splice,Finset.mem_compl,hx,not_false_eq_true,ite_true] at hz ⊢
        rw [hz]
    · rcases he e with h₁|h₁|⟨h₁,h₂⟩
      · exact .inl h₁
      · exact .inr (.inl h₁)
      · exact .inr (.inr ⟨.inr (hn h₁),.inr (hn h₂)⟩)
  · intro Y B hY hA
    refine predict g ξ h (coord_cont c x) hY.meas hY.bound fun η τ => hA _ _ fun y hy => ?_
    have hn : y ∉ U := fun hm => (hu y hm).not_gt hy
    change splice Uᶜ τ η y = η y
    simp [splice,hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition
end
