module

public import ONModel3D.StatisticalMechanics.ExternalField.Statement
public import ONModel3D.StatisticalMechanics.LeeYang.Pressure
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Linear
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Identity

/-! Linear dependence of the free action on its two profiles, and the
covariance of a site-dependent field along one axis with a window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Limit

open MeasureTheory
open LayerBridge.Capacity (covariance_sub covariance_scale)
open FixedCenter.Large.Radial (covariance_sum)

variable {N : ℕ+} {β : ℝ} {Λ S : Finset Site} {w A z l : Profile N} {a e : Fin N}

theorem continuous_coordinate (x : ↥Λ) (j : Fin N) :
    Continuous fun η : Pattern N Λ => (η x).val j :=
  (EuclideanSpace.proj j).continuous.comp (continuous_subtypeVal.comp (continuous_apply x))

theorem continuous_source (Λ : Finset Site) (w A : Profile N) : Continuous (source Λ w A) :=
  continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun j _ =>
    (continuous_const.mul (continuous_coordinate x j)).sub
      (continuous_const.mul ((continuous_coordinate x j).pow 2))

theorem continuous_field (Λ : Finset Site) (x : Site) :
    Continuous fun η : Pattern N Λ => field Λ 0 η x := by
  by_cases hx : x ∈ Λ
  · simp only [field, dite_eq_left hx]
    exact continuous_subtypeVal.comp (continuous_apply _)
  · simp only [field, dite_eq_right hx]
    exact continuous_const

theorem continuous_action (β : ℝ) (Λ : Finset Site) (w A : Profile N) :
    Continuous (action β Λ w A) :=
  (continuous_const.mul (continuous_finsetSum _ fun b _ =>
    (continuous_field Λ b.1).inner (𝕜 := ℝ) (continuous_field Λ _))).add (continuous_source Λ w A)

theorem source_line (w A z l : Profile N) (s : ℝ) (η : Pattern N Λ) :
    source Λ (w + s • z) (A + s • l) η = source Λ w A η + s * source Λ z l η := by
  simp only [source, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem action_line (β : ℝ) (w A z l : Profile N) (s : ℝ) :
    action β Λ (w + s • z) (A + s • l) = fun η => action β Λ w A η + s * source Λ z l η := by
  funext η
  rw [action, source_line, action, add_assoc]

/-- A field of varying strength along one coordinate. -/
def ramp (e : Fin N) (q : Site → ℝ) : Profile N := fun x j => if j = e then q x else 0

theorem ramp_const (e : Fin N) (h : ℝ) : ramp e (fun _ => h) = axial e h := rfl

theorem ramp_add (e : Fin N) (q p : Site → ℝ) : ramp e (q + p) = ramp e q + ramp e p := by
  funext x j
  by_cases hj : j = e <;> simp [ramp, hj]

theorem source_ramp (e : Fin N) (q : Site → ℝ) (η : Pattern N Λ) :
    source Λ (ramp e q) 0 η = ∑ x : ↥Λ, q x.val * (η x).val e := by
  simp [source, ramp, ite_mul]

/-- The covariance is bounded once each pair of a coordinate and a first or
second power is bounded at the sites that contribute. -/
theorem abs_covariance_source_le {H : Pattern N Λ → ℝ} (hH : Continuous H) {r E : ℝ}
    (hr : 0 ≤ r) (hE : 0 ≤ E) (hw : IsWindow a r S z l) (q : Site → ℝ)
    (h : ∀ x y : ↥Λ, q x.val ≠ 0 → y.val ∈ S → ∀ j ≠ a, ∀ n ∈ Set.Icc 1 2,
      |LeeYang.covariance H (fun η => (η x).val e) (fun η => ((η y).val j)^n)| ≤ E) :
    |LeeYang.covariance H (source Λ (ramp e q) 0) (source Λ z l)| ≤
      (∑ x : ↥Λ, |q x.val|) * (S.card * (N * (2 * r)) * E) := by
  classical
  let K (x y : ↥Λ) (j : Fin N) := z y.val j * LeeYang.covariance H (fun η => (η x).val e)
      (fun η => (η y).val j) - l y.val j * LeeYang.covariance H (fun η => (η x).val e)
      (fun η => ((η y).val j)^2)
  have hx (x : ↥Λ) := continuous_coordinate (N := N) x e
  have hqx (x : ↥Λ) : Continuous fun η : Pattern N Λ => q x.val * (η x).val e :=
    continuous_const.mul (hx x)
  have hz (y : ↥Λ) (j : Fin N) : Continuous fun η : Pattern N Λ => z y.val j * (η y).val j :=
    continuous_const.mul (continuous_coordinate y j)
  have hl (y : ↥Λ) (j : Fin N) : Continuous fun η : Pattern N Λ => l y.val j * ((η y).val j)^2 :=
    continuous_const.mul ((continuous_coordinate y j).pow 2)
  have hd (y : ↥Λ) (j : Fin N) : Continuous fun η : Pattern N Λ =>
      z y.val j * (η y).val j - l y.val j * ((η y).val j)^2 := (hz y j).sub (hl y j)
  have hs (y : ↥Λ) : Continuous fun η : Pattern N Λ =>
      ∑ j, (z y.val j * (η y).val j - l y.val j * ((η y).val j)^2) :=
    continuous_finsetSum _ fun j _ => hd y j
  have he : LeeYang.covariance H (source Λ (ramp e q) 0) (source Λ z l) =
      ∑ x : ↥Λ, q x.val * ∑ y : ↥Λ, ∑ j, K x y j := by
    rw [LeeYang.covariance_comm, funext (source_ramp (Λ := Λ) e q),
      covariance_sum hH (continuous_source Λ z l) Finset.univ fun x _ => hqx x]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [covariance_scale, LeeYang.covariance_comm]
    refine congrArg (q x.val * ·) ?_
    unfold source
    rw [covariance_sum hH (hx x) Finset.univ fun y _ => hs y]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [covariance_sum hH (hx x) Finset.univ fun j _ => hd y j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [covariance_sub hH (hx x) (hz y j) (hl y j), covariance_scale, covariance_scale]
  have hk (x : ↥Λ) (hq : q x.val ≠ 0) :
      |∑ y : ↥Λ, ∑ j, K x y j| ≤ S.card * (N * (2 * r)) * E := by
    have hs (y : ↥Λ) (j : Fin N) : |K x y j| ≤ if y.val ∈ S then 2 * r * E else 0 := by
      by_cases hy : y.val ∈ S
      · rw [ite_eq_left hy]
        by_cases hj : j = a
        · simp only [K, hj, hw.axis_field, hw.axis_pin, zero_mul, sub_zero, abs_zero]
          positivity
        · have h1 := h x y hq hy j hj 1 (by norm_num)
          have h2 := h x y hq hy j hj 2 (by norm_num)
          simp only [pow_one] at h1
          have hp := hw.pin_mem y.val j
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hp.1]
          have h3 := mul_le_mul (hw.field_le y.val j) h1 (abs_nonneg _) hr
          have h4 := mul_le_mul hp.2 h2 (abs_nonneg _) hr
          linarith only [h3, h4]
      · simp [K, hy, hw.field_support y.val hy, hw.pin_support y.val hy]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun y _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hs y j)).trans ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum, Finset.sum_coe_sort Λ (fun y => if y ∈ S then 2 * r * E else 0),
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc : ((Λ.filter (· ∈ S)).card : ℝ) ≤ S.card := by
      exact_mod_cast Finset.card_le_card fun x hx => (Finset.mem_filter.mp hx).2
    have hp : (0:ℝ) ≤ N * (2 * r * E) := by positivity
    calc
      _ = ((Λ.filter (· ∈ S)).card : ℝ) * (N * (2 * r * E)) := by ring
      _ ≤ S.card * (N * (2 * r * E)) := mul_le_mul_of_nonneg_right hc hp
      _ = _ := by ring
  rw [he, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  by_cases hq : q x.val = 0
  · simp [hq]
  · exact mul_le_mul_of_nonneg_left (hk x hq) (abs_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Limit
end
