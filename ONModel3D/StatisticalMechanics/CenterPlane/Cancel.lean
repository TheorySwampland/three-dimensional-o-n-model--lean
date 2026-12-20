module

public import ONModel3D.StatisticalMechanics.CenterPlane.Factor
public import ONModel3D.StatisticalMechanics.CenterPlane.PlaneChange
public import ONModel3D.StatisticalMechanics.CenterPlane.GramEquality
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.Ring

/-! Cancellation of a lower normal weight after an independent change
on the plane, center-plane/short.md, lines 63–68. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open MeasureTheory PhaseDiagram

variable {N : ℕ+} {μ : ProbabilityMeasure (SpinConfiguration N)}
  {β : ℝ} {k : Fin 3} {D : Finset Site} {x : Site}

theorem reflected_front_inverse_mul (β : ℝ) (hD : (D : Set Site) ⊆ plane k)
    (g : Site → Rot N) (σ : SpinConfiguration N) :
    reflected k (front β k D (fun y => (g y).symm)) (turn D g σ) *
        reflected k (front β k D g) σ = 1 := by
  rw [reflected_apply, reflected_apply, front_apply, front_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun y hy => ?_
  have hyk : y k = 0 := hD hy
  have hn : y - Pi.single k 1 ∉ D := by
    intro h
    have he : (y - Pi.single k 1 : Site) k = 0 := hD h
    simp [hyk] at he
  have hi : rotateSpin (g y).symm (rotateSpin (g y) (σ y)) = σ y :=
    (rotateSpin (g y)).symm_apply_apply _
  simp only [normalWeight_apply, flip_plane k _ (hD hy), flip_above k _ (hD hy),
    turn, ite_eq_left hy, ite_eq_right hn, hi, ← Real.exp_add, ← mul_add, ← inner_add_left,
    sub_add_sub_cancel, sub_self, inner_zero_left, mul_zero, Real.exp_zero]

theorem normalWeight_turn (β : ℝ) (hD : (D : Set Site) ⊆ plane k)
    (hx : x ∈ plane k) (hn : x ∉ D) (g : Site → Rot N) (u : Rot N) (σ : SpinConfiguration N) :
    normalWeight β k x u (turn D g σ) = normalWeight β k x u σ := by
  have hy : x + Pi.single k 1 ∉ D := by
    intro h
    have he : (x + Pi.single k 1 : Site) k = 0 := hD h
    simp [show x k = 0 from hx] at he
  simp only [normalWeight_apply, turn, ite_eq_right hn, ite_eq_right hy]

private theorem flat_mul_condExp (hg : IsGibbsState β μ) (hD : (D : Set Site) ⊆ plane k)
    (g : Site → Rot N) (H : C(SpinConfiguration N, ℝ))
    (hH : ∀ σ, H (turn D g σ) = H σ) :
    ⇑(flatWeight β k D g) * μ.toMeasure[⇑(H * front β k D g) | observed N (plane k)]
      =ᵐ[μ.toMeasure] (gram μ k H (front β k D (fun y => (g y).symm)) ∘ turn D g) *
        μ.toMeasure[⇑(changeWeight β D g) | observed N (plane k)] := by
  let J := front β k D (fun y => (g y).symm)
  let R := front β k D g
  let W := flatWeight β k D g
  have hc : StronglyMeasurable[observed N (plane k)] (⇑W) :=
    (measurable_observed W.continuous.measurable (depends_flatWeight β hD g)).stronglyMeasurable
  have hi (A : C(SpinConfiguration N, ℝ)) : Integrable (⇑A) μ.toMeasure :=
    A.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have ht := condExp_turn hg hD g (H * reflected k J)
  have he : (⇑(H * reflected k J) ∘ turn D g) * ⇑(changeWeight β D g) = ⇑W * ⇑(H * R) := by
    funext σ
    rw [changeWeight_factor β hD g]
    change H (turn D g σ) * reflected k J (turn D g σ) * (W σ * (R σ * reflected k R σ)) =
      W σ * (H σ * R σ)
    rw [hH]
    calc
      _ = (reflected k J (turn D g σ) * reflected k R σ) * (W σ * (H σ * R σ)) := by ring
      _ = _ := by rw [show reflected k J (turn D g σ) * reflected k R σ = 1 from
        reflected_front_inverse_mul β hD g σ, one_mul]
  rw [he] at ht
  exact (condExp_mul_of_stronglyMeasurable_left hc (hi (W * (H * R))) (hi (H * R))).symm.trans ht

theorem condExp_mul_front_of_factor (hg : IsGibbsState β μ)
    (hD : (D : Set Site) ⊆ plane k) (g : Site → Rot N) (F : C(SpinConfiguration N, ℝ))
    (hF : ∀ σ, F (turn D g σ) = F σ)
    (he : ∀ᵐ σ ∂μ.toMeasure, gram μ k F (front β k D (fun y => (g y).symm)) σ =
      (μ.toMeasure[⇑F | observed N (plane k)] σ) *
      (μ.toMeasure[⇑(reflected k (front β k D (fun y => (g y).symm))) | observed N (plane k)] σ)) :
    μ.toMeasure[⇑(F * front β k D g) | observed N (plane k)] =ᵐ[μ.toMeasure]
      (μ.toMeasure[⇑F | observed N (plane k)] ∘ turn D g) *
      μ.toMeasure[⇑(front β k D g) | observed N (plane k)] := by
  have hq : QuasiMeasurePreserving (turn D g) μ.toMeasure μ.toMeasure :=
    ⟨(continuous_turn D g).aemeasurable, (map_turn_equivalent hg D g).1⟩
  have h1 := flat_mul_condExp hg hD g 1 (fun _ => rfl)
  simp only [gram, one_mul] at h1
  filter_upwards [flat_mul_condExp hg hD g F hF, h1, hq.ae he] with σ hσ hh ht
  simp only [Pi.mul_apply, Function.comp_apply] at hσ hh ⊢
  apply mul_left_cancel₀ (flatWeight_pos β k D g σ).ne'
  rw [hσ, ht, mul_assoc, ← hh, mul_left_comm]

theorem condExp_normalWeight_mul_front_of_gram (hg : IsGibbsState β μ) (hr : Reflects k μ)
    (hD : (D : Set Site) ⊆ plane k) (hx : x ∈ plane k) (hn : x ∉ D)
    (g : Site → Rot N) (u : Rot N)
    (he : ∀ᵐ σ ∂μ.toMeasure,
      gram μ k (normalWeight β k x u) (front β k D (fun y => (g y).symm)) σ =
        (μ.toMeasure[⇑(normalWeight β k x u) | observed N (plane k)] σ) *
        (μ.toMeasure[⇑(front β k D (fun y => (g y).symm)) | observed N (plane k)] σ)) :
    μ.toMeasure[⇑(normalWeight β k x u * front β k D g) | observed N (plane k)] =ᵐ[μ.toMeasure]
      (μ.toMeasure[⇑(normalWeight β k x u) | observed N (plane k)] ∘ turn D g) *
      μ.toMeasure[⇑(front β k D g) | observed N (plane k)] := by
  refine condExp_mul_front_of_factor hg hD g _ (normalWeight_turn β hD hx hn g u) ?_
  filter_upwards [he, hr.condExp_reflected (front β k D (fun y => (g y).symm))] with σ hσ hJ
  rw [hσ, hJ]

theorem condExp_normalWeight_mul_front (hg : IsGibbsState β μ) (hr : Reflects k μ)
    (hp : Positive k μ) (hD : (D : Set Site) ⊆ plane k) (hx : x ∈ plane k) (hn : x ∉ D)
    (g : Site → Rot N) (u : Rot N)
    (he : ∀ᵐ σ ∂μ.toMeasure, (μ.toMeasure[⇑(normalWeight β k x u) | observed N (plane k)] σ)^2 =
      gram μ k (normalWeight β k x u) (normalWeight β k x u) σ) :
    μ.toMeasure[⇑(normalWeight β k x u * front β k D g) | observed N (plane k)] =ᵐ[μ.toMeasure]
      (μ.toMeasure[⇑(normalWeight β k x u) | observed N (plane k)] ∘ turn D g) *
      μ.toMeasure[⇑(front β k D g) | observed N (plane k)] := by
  have hF : DependsOn (⇑(normalWeight β k x u)) {z : Site | 0 ≤ z k} := by
    have hs : (↑({x} : Finset Site) : Set Site) ⊆ plane k := by simpa using hx
    simpa only [front_singleton] using depends_front_half β hs (fun _ => u)
  refine condExp_normalWeight_mul_front_of_gram hg hr hD hx hn g u ?_
  filter_upwards [he, gram_eq_of_sq_eq hr hp hF
    (depends_front_half β hD (fun y => (g y).symm))] with σ hσ hJ
  exact hJ hσ

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
end
