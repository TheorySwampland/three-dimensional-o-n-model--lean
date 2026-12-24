module

public import ONModel3D.StatisticalMechanics.ExternalField.Mixed.Tail

/-! Two translated windows have a covariance that decays exponentially
in the distance of their positions. The constant depends on the window only. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Mixed

open MeasureTheory LeeYang
open LayerBridge.Capacity (covariance_add covariance_sub covariance_scale)

variable {N : ℕ+} {β r : ℝ} {Λ S : Finset Site} {a : Fin N} {z l : Profile N}

/-- One site and one component of a source. -/
def term (z l : Profile N) (p : ↥Λ × Fin N) (η : Pattern N Λ) : ℝ :=
  z p.1.val p.2 * (η p.1).val p.2 - l p.1.val p.2 * ((η p.1).val p.2)^2

theorem continuous_term (z l : Profile N) (p : ↥Λ × Fin N) : Continuous (term z l p) :=
  (continuous_const.mul (continuous_component p.1 p.2)).sub
    (continuous_const.mul ((continuous_component p.1 p.2).pow 2))

theorem source_eq (z l : Profile N) :
    source Λ z l = fun η => ∑ p : ↥Λ × Fin N, term z l p η := by
  funext η
  rw [Fintype.sum_prod_type]
  rfl

theorem abs_combine_le {α β' γ δ' K x y u v : ℝ} (hα : |α| ≤ r) (hβ : |β'| ≤ r) (hγ : |γ| ≤ r)
    (hδ : |δ'| ≤ r) (hx : |x| ≤ K) (hy : |y| ≤ K) (hu : |u| ≤ K) (hv : |v| ≤ K) :
    |α * (γ * x - δ' * y) - β' * (γ * u - δ' * v)| ≤ 4 * r^2 * K := by
  have hr : 0 ≤ r := (abs_nonneg α).trans hα
  have h1 {p q w : ℝ} (hp : |p| ≤ r) (hq : |q| ≤ r) (hw : |w| ≤ K) : |p * (q * w)| ≤ r^2 * K := by
    rw [abs_mul, abs_mul, pow_two, mul_assoc]
    exact mul_le_mul hp (mul_le_mul hq hw (abs_nonneg _) hr) (by positivity) hr
  have e : α * (γ * x - δ' * y) - β' * (γ * u - δ' * v) =
      (α * (γ * x) - α * (δ' * y)) - (β' * (γ * u) - β' * (δ' * v)) := by ring
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) (abs_sub _ _)).trans ?_)
  linarith only [h1 hα hγ hx, h1 hα hδ hy, h1 hβ hγ hu, h1 hβ hδ hv]

theorem covariance_term_le {w A z' l' : Profile N} {p q : ↥Λ × Fin N} {K : ℝ}
    (hz : |z p.1.val p.2| ≤ r) (hl : |l p.1.val p.2| ≤ r)
    (hz' : |z' q.1.val q.2| ≤ r) (hl' : |l' q.1.val q.2| ≤ r)
    (h : ∀ m ∈ Set.Icc 1 2, ∀ n ∈ Set.Icc 1 2, |covariance (action β Λ w A)
      (fun η => ((η p.1).val p.2)^m) (fun η => ((η q.1).val q.2)^n)| ≤ K) :
    |covariance (action β Λ w A) (term z l p) (term z' l' q)| ≤ 4 * r^2 * K := by
  have hH := continuous_action β Λ w A
  have hp := continuous_component p.1 p.2
  have hq := continuous_component q.1 q.2
  have h1 (F : Pattern N Λ → ℝ) (hF : Continuous F) :
      covariance (action β Λ w A) F (term z' l' q) =
        z' q.1.val q.2 * covariance (action β Λ w A) F (fun η => ((η q.1).val q.2)^1) -
          l' q.1.val q.2 * covariance (action β Λ w A) F (fun η => ((η q.1).val q.2)^2) := by
    simp only [pow_one]
    rw [← covariance_scale, ← covariance_scale]
    exact covariance_sub hH hF (continuous_const.mul hq) (continuous_const.mul (hq.pow 2))
  have h2 : covariance (action β Λ w A) (term z l p) (term z' l' q) =
      z p.1.val p.2 * covariance (action β Λ w A) (fun η => ((η p.1).val p.2)^1) (term z' l' q) -
        l p.1.val p.2 *
          covariance (action β Λ w A) (fun η => ((η p.1).val p.2)^2) (term z' l' q) := by
    simp only [pow_one]
    rw [← covariance_scale_left, ← covariance_scale_left, covariance_comm,
      covariance_comm _ (fun η => z p.1.val p.2 * (η p.1).val p.2),
      covariance_comm _ (fun η => l p.1.val p.2 * ((η p.1).val p.2)^2)]
    exact covariance_sub hH (continuous_term z' l' q) (continuous_const.mul hp)
      (continuous_const.mul (hp.pow 2))
  have hp1 : Continuous fun η : Pattern N Λ => ((η p.1).val p.2)^1 := hp.pow 1
  have hp2 : Continuous fun η : Pattern N Λ => ((η p.1).val p.2)^2 := hp.pow 2
  rw [h2, h1 _ hp1, h1 _ hp2]
  have m1 : (1:ℕ) ∈ Set.Icc 1 2 := by simp
  have m2 : (2:ℕ) ∈ Set.Icc 1 2 := by simp
  exact abs_combine_le hz hl hz' hl' (h 1 m1 1 m1) (h 1 m1 2 m2) (h 2 m2 1 m1) (h 2 m2 2 m2)

theorem card_translate_le (Λ S : Finset Site) (x : Site) :
    (Finset.univ.filter fun u : ↥Λ => u.val - x ∈ S).card ≤ S.card := by
  refine Finset.card_le_card_of_injOn (fun u : ↥Λ => u.val - x)
    (fun u hu => (Finset.mem_filter.mp hu).2) fun u _ v _ h => Subtype.ext ?_
  exact sub_left_injective h

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Mixed
end
