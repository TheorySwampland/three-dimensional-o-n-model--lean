module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Single
public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Good
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The average of the predictions over the random set. Its quadrant derivative
is the average of the derivatives, and its distance from the prediction by the
whole plane is `O(√ε)`, continuity/scalar-variance/equality.md, (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut

open MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Mark (Axes)
open Color (shade paint cover swirlAt Disintegrates)
open Markov (given level lower upper)

variable {N : ℕ+} {β C CD Cf ε : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F : SpinConfiguration N → ℝ} {S : Finset Site} {x : Site} {q r J M n R : ℕ}
  {K : Site → SpinConfiguration N → ℝ} {w : Finset Site → ℝ}
  {g : Site → SpinConfiguration N → Signs → ℝ} {b : ℝ}
  {Δ : Finset Site → Site → SpinConfiguration N → ℝ}

theorem integral_combination {I : Type*} (s : Finset I) (c : I → ℝ) {g : I → Signs → ℝ}
    (hg : ∀ i ∈ s, Continuous (g i)) (η : SpinConfiguration N) :
    ∫ ω, ∑ i ∈ s, c i * g i ω ∂signLaw β E η = ∑ i ∈ s, c i * ∫ ω, g i ω ∂signLaw β E η := by
  simp only [← integral_const_mul]
  exact integral_finsetSum _ fun i hi => (integrable_signs (hg i hi) η).const_mul (c i)

/-- The derivative is linear in the function and its rotations. -/
theorem respond_sum (hg : IsReading g b) {I : Type*} (s : Finset I) (c : I → ℝ) {H : I → SpinConfiguration N → ℝ}
    {D : I → Site → SpinConfiguration N → ℝ} (hH : ∀ i ∈ s, Continuous (H i))
    (hD : ∀ i ∈ s, ∀ x, Continuous (D i x)) (x : Site) (η : SpinConfiguration N) :
    respond β E g (fun σ => ∑ i ∈ s, c i * H i σ) (fun x σ => ∑ i ∈ s, c i * D i x σ) x η =
      ∑ i ∈ s, c i * respond β E g (H i) (D i) x η := by
  have hs : Continuous fun ω : Signs => sign (ω.1 x) * sign (ω.2 x) :=
    ((Frozen.continuous_sign x).comp continuous_fst).mul
      ((Frozen.continuous_sign x).comp continuous_snd)
  have hc := hg.continuous_right x η
  have e1 : ∫ ω, sign (ω.1 x) * sign (ω.2 x) *
      ∑ i ∈ s, c i * D i x (paint E ω.1 ω.2 (cover E η)) ∂signLaw β E η =
      ∑ i ∈ s, c i * ∫ ω, sign (ω.1 x) * sign (ω.2 x) *
        D i x (paint E ω.1 ω.2 (cover E η)) ∂signLaw β E η := by
    refine Eq.trans ?_ (integral_combination s c (g := fun i ω => sign (ω.1 x) * sign (ω.2 x) *
      D i x (paint E ω.1 ω.2 (cover E η)))
        (fun i hi => hs.mul (continuous_lift_right (hD i hi x) η)) η)
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∫ ω, (∑ i ∈ s, c i * H i (paint E ω.1 ω.2 (cover E η))) * g x η ω ∂signLaw β E η =
      ∑ i ∈ s, c i * ∫ ω, H i (paint E ω.1 ω.2 (cover E η)) * g x η ω ∂signLaw β E η := by
    refine Eq.trans ?_ (integral_combination s c (g := fun i ω => H i (paint E ω.1 ω.2 (cover E η)) *
      g x η ω) (fun i hi => (continuous_lift_right (hH i hi) η).mul hc) η)
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [Finset.sum_mul, mul_assoc]
  have e3 : ∫ ω, ∑ i ∈ s, c i * H i (paint E ω.1 ω.2 (cover E η)) ∂signLaw β E η =
      ∑ i ∈ s, c i * ∫ ω, H i (paint E ω.1 ω.2 (cover E η)) ∂signLaw β E η :=
    integral_combination s c (fun i hi => continuous_lift_right (hH i hi) η) η
  simp only [respond, signCov, lift]
  rw [e1, e2, e3, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

open scoped Classical in
/-- The derivatives of the prediction from `S`, and zero if there are none. -/
def turn (β : ℝ) (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N)) (CD : ℝ)
    (F : SpinConfiguration N → ℝ) (S : Finset Site) : Site → SpinConfiguration N → ℝ :=
  if h : ∃ D, IsTurn β E ν CD S F D then h.choose else 0

/-- The average of a family of functions over the random set. -/
def blend (M : ℕ) (w : Finset Site → ℝ) (Δ : Finset Site → Site → SpinConfiguration N → ℝ)
    (x : Site) (σ : SpinConfiguration N) : ℝ :=
  ∑ S ∈ (box M).powerset, w S * Δ S x σ

/-- The random sets which occur. -/
def live (M : ℕ) (w : Finset Site → ℝ) : Finset (Finset Site) :=
  {S ∈ (box M).powerset | w S ≠ 0}

theorem sum_live (M : ℕ) (w f : Finset Site → ℝ) :
    ∑ S ∈ (box M).powerset, w S * f S = ∑ S ∈ live M w, w S * f S :=
  (Finset.sum_filter_of_ne fun _ _ h => left_ne_zero_of_mul h).symm

theorem ne_zero_of_live (h : S ∈ live M w) : w S ≠ 0 := (Finset.mem_filter.mp h).2

theorem sum_live_one (h : IsMixture M n w) : ∑ S ∈ live M w, w S = 1 := by
  have h1 := sum_live M w fun _ => 1
  simp only [mul_one] at h1
  exact h1.symm.trans h.total

/-- The reading is exterior to the box, and the family `Δ` is bounded by the
increments of its predictions. -/
structure IsSetting (ν : ProbabilityMeasure (SpinConfiguration N)) (CD : ℝ) (M n : ℕ)
    (w : Finset Site → ℝ) (F : SpinConfiguration N → ℝ)
    (Δ : Finset Site → Site → SpinConfiguration N → ℝ) : Prop where
  mixture : IsMixture M n w
  continuous : Continuous F
  exterior : ∀ S ⊆ outer M, DependsOn F ((S : Set Site)ᶜ)
  loose : ∀ S ⊆ outer M, IsLoose ν CD S F (Δ S)

theorem exists_turn (h : HasRotation β ν) : ∃ CD : ℝ, 0 ≤ CD ∧ ∀ (E : Axes N) (S : Finset Site)
    (F : SpinConfiguration N → ℝ), Continuous F → DependsOn F ((S : Set Site)ᶜ) →
      IsTurn β E ν CD S F (turn β E ν CD F S) := by
  classical
  obtain ⟨CD, h0, h1⟩ := h
  refine ⟨CD, h0, fun E S F hF hd => ?_⟩
  obtain ⟨D, a, b, c, d⟩ := h1 E S F hF hd
  have h2 : ∃ D, IsTurn β E ν CD S F D := ⟨D, ⟨a, c, d⟩, b⟩
  rw [turn, dite_eq_left h2]
  exact h2.choose_spec

namespace IsSetting

theorem live_subset (h : IsSetting ν CD M n w F Δ) (hS : S ∈ live M w) : S ⊆ outer M :=
  h.mixture.subset_outer (ne_zero_of_live hS)

theorem respond_rough (h : IsSetting ν CD M n w F Δ) (hg : IsReading g b) (x : Site) (η : SpinConfiguration N) :
    respond β E g (rough β ν M w F) (blend M w Δ) x η =
      ∑ S ∈ live M w, w S * respond β E g (predict β ν S F) (Δ S) x η := by
  have e1 : rough β ν M w F = fun σ => ∑ S ∈ live M w, w S * predict β ν S F σ :=
    funext fun σ => sum_live M w fun S => predict β ν S F σ
  have e2 : blend M w Δ = fun x σ => ∑ S ∈ live M w, w S * Δ S x σ :=
    funext fun x => funext fun σ => sum_live M w fun S => Δ S x σ
  rw [e1, e2]
  exact respond_sum hg _ _ (fun S hS => continuous_predict h.continuous (h.exterior S (h.live_subset hS)))
    (fun S hS => (h.loose S (h.live_subset hS)).continuous) x η

/-- The averaged prediction is a smooth local function. -/
theorem smooth (h : IsSetting ν CD M n w F Δ)
    (hd : ∀ S ⊆ outer M, ∀ x σ, HasDerivAt (fun θ => predict β ν S F (swirlAt E x θ σ)) (Δ S x σ) 0) :
    Continuous (rough β ν M w F) ∧ DependsOn (rough β ν M w F) (box M : Set Site) ∧
      (∀ x, Continuous (blend M w Δ x)) ∧ (∀ x ∉ box M, ∀ σ, blend M w Δ x σ = 0) ∧
      ∀ x σ, HasDerivAt (fun θ => rough β ν M w F (swirlAt E x θ σ)) (blend M w Δ x σ) 0 := by
  have e1 : rough β ν M w F = fun σ => ∑ S ∈ live M w, w S * predict β ν S F σ :=
    funext fun σ => sum_live M w fun S => predict β ν S F σ
  have e2 : blend M w Δ = fun x σ => ∑ S ∈ live M w, w S * Δ S x σ :=
    funext fun x => funext fun σ => sum_live M w fun S => Δ S x σ
  have hb {S : Finset Site} (hS : S ∈ live M w) : (frontier S : Set Site) ⊆ (box M : Set Site) :=
    Finset.coe_subset.mpr ((frontier_subset S).trans
      (h.mixture.subset_box (ne_zero_of_live hS)))
  rw [e1, e2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_finsetSum _ fun S hS => continuous_const.mul
      (continuous_predict h.continuous (h.exterior S (h.live_subset hS)))
  · exact fun σ τ hστ => Finset.sum_congr rfl fun S hS =>
      congrArg (w S * ·) (((dependsOn_predict β ν S F).mono (hb hS)) hστ)
  · exact fun x => continuous_finsetSum _ fun S hS => continuous_const.mul
      ((h.loose S (h.live_subset hS)).continuous x)
  · exact fun x hx σ => Finset.sum_eq_zero fun S hS => by
      rw [(h.loose S (h.live_subset hS)).zero x fun hc => hx (hb hS hc), mul_zero]
  · exact fun x σ => HasDerivAt.fun_sum fun S hS =>
      (hd S (h.live_subset hS) x σ).const_mul (w S)

/-- The prediction from each set which occurs is close to the prediction by the plane. -/
theorem close_single (h : IsSetting ν CD M n w F Δ) (hβ : 0 < β) (hp : IsPhase β ν)
    (hl : DependsOn F (lower 0 0)) {δ : ℝ}
    (hδ : gain ν F (upper 0 0) - gain ν F (inner M n) ≤ δ) (hS : S ∈ live M w) :
    ∫ σ, (predict β ν S F σ - given ν (level 0 0) F σ) ^ 2 ∂ν.toMeasure ≤ δ := by
  have hF := h.continuous
  have hup := Markov.given_upper hβ hp 0 0 (hF.integrable_of_hasCompactSupport (.of_compactSpace _))
    (strongly_of_dependsOn hF hl)
  have hout : (S : Set Site) ⊆ upper 0 0 := fun x hx =>
    (rim_le_iff.mp (mem_outer.mp (h.live_subset hS hx))).1
  have e1 := integral_given_sub_sq (ν := ν) hF hout
  have e2 := gain_mono (ν := ν) hF (Finset.coe_subset.mpr
    (h.mixture.inner_subset (ne_zero_of_live hS)))
  refine le_trans (le_of_eq ?_) (show gain ν F (upper 0 0) - gain ν F S ≤ δ by linarith only [e2, hδ])
  rw [← e1]
  refine integral_congr_ae ?_
  filter_upwards [hup, predict_ae hp.gibbs hF (h.exterior S (h.live_subset hS))] with σ h1 h2
  rw [h1, h2]
  ring

/-- The averaged prediction is close to the prediction by the plane. -/
theorem close (h : IsSetting ν CD M n w F Δ) (hβ : 0 < β) (hp : IsPhase β ν)
    (hl : DependsOn F (lower 0 0)) {δ : ℝ}
    (hδ : gain ν F (upper 0 0) - gain ν F (inner M n) ≤ δ) :
    ∫ σ, (rough β ν M w F σ - given ν (level 0 0) F σ) ^ 2 ∂ν.toMeasure ≤ δ := by
  have hF := h.continuous
  have hb {S : Finset Site} (hS : S ∈ live M w) :
      ∫ σ, (predict β ν S F σ - given ν (level 0 0) F σ) ^ 2 ∂ν.toMeasure ≤ δ :=
    h.close_single hβ hp hl hδ hS
  have hm (S : Finset Site) (hS : S ∈ live M w) :
      Integrable (fun σ => (predict β ν S F σ - given ν (level 0 0) F σ) ^ 2) ν.toMeasure := by
    have h1 : MemLp (predict β ν S F) 2 ν.toMeasure :=
      (continuous_predict hF (h.exterior S (h.live_subset hS))).memLp_of_hasCompactSupport
        (.of_compactSpace _)
    exact (h1.sub (Markov.memLp_given ν (level 0 0) ⟨F, hF⟩)).integrable_sq
  have hw (S : Finset Site) : 0 ≤ w S := h.mixture.nonneg S
  have hpt (σ : SpinConfiguration N) : (rough β ν M w F σ - given ν (level 0 0) F σ) ^ 2 ≤
      ∑ S ∈ live M w, w S * (predict β ν S F σ - given ν (level 0 0) F σ) ^ 2 := by
    have e : rough β ν M w F σ - given ν (level 0 0) F σ =
        ∑ S ∈ live M w, w S * (predict β ν S F σ - given ν (level 0 0) F σ) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_live_one h.mixture, one_mul]
      exact congrArg (· - _) (sum_live M w fun S => predict β ν S F σ)
    rw [e]
    have h1 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (live M w) (f := w)
      (g := fun S => w S * (predict β ν S F σ - given ν (level 0 0) F σ) ^ 2)
      (r := fun S => w S * (predict β ν S F σ - given ν (level 0 0) F σ)) (fun S _ => hw S)
      (fun S _ => mul_nonneg (hw S) (sq_nonneg _)) (fun S _ => le_of_eq (by ring))
    rwa [sum_live_one h.mixture, one_mul] at h1
  have hi := integrable_finsetSum (live M w) fun S hS => (hm S hS).const_mul (w S)
  refine (integral_mono_of_nonneg (ae_of_all _ fun σ => sq_nonneg _) hi (ae_of_all _ hpt)).trans ?_
  rw [integral_finsetSum _ fun S hS => (hm S hS).const_mul (w S)]
  simp only [integral_const_mul]
  refine (Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (hb hS) (hw S)).trans_eq ?_
  rw [← Finset.sum_mul, sum_live_one h.mixture, one_mul]

end IsSetting

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut
end
