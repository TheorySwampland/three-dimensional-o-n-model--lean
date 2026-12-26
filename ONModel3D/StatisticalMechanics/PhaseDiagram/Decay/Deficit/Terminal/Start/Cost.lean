module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Start
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Sum

/-! Polynomial mirror count and the summable loss over all initial orders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Start

open Finset Filter

variable {A κ δ u : ℝ} {R r : ℕ}

/-- One threshold pays the polynomial number of mirrors out of the
difference between the two order exponents. -/
structure Large (A : ℝ) (r : ℕ) : Prop where
  order : 96 ≤ r
  reserve : A+2 ≤ 0.03*(r:ℝ)

theorem large (A : ℝ) : ∀ᶠ r : ℕ in atTop, Large A r := by
  have he : ∀ᶠ r : ℕ in atTop, (A+2)/0.03 ≤ (r:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [he, eventually_ge_atTop 96] with r hr h
  exact ⟨h, (div_le_iff₀' (by norm_num : (0:ℝ) < 0.03)).mp hr⟩

theorem Large.one (h : Large A r) : 1 ≤ r := by have := h.order; omega

theorem Large.count (h : Large A r) (hA : 0 ≤ A) (S : Finset Site) :
    (#(planes S A R r):ℝ) ≤ (r:ℝ)^(A+2) := by
  have hr : (96:ℝ) ≤ r := by exact_mod_cast h.order
  refine (count_planes S hA h.one).trans
    ((mul_le_mul_of_nonneg_right hr (by positivity)).trans_eq ?_)
  rw [mul_comm, ← Real.rpow_add_one (by linarith : (r:ℝ) ≠ 0),
    show A + 1 + 1 = A+2 by ring]

theorem Large.price (h : Large A r) (hA : 0 ≤ A) (S : Finset Site) (hu : 0 ≤ u) :
    (#(planes S A R r):ℝ) * ((r:ℝ)^(0.37*(r:ℝ)) * u^(1/16:ℝ)) ≤
      (r:ℝ)^(0.4*(r:ℝ)) * u^(1/16:ℝ) := by
  have hr : (1:ℝ) ≤ r := by exact_mod_cast h.one
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (h.count hA S) (by positivity)).trans ?_) (by positivity)
  rw [← Real.rpow_add (by linarith : (0:ℝ) < r)]
  exact Real.rpow_le_rpow_of_exponent_le hr (by linarith [h.reserve])

theorem order_cost (hκ : 0 < κ) (hδ : 0 < δ) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, (∀ r ≥ firstOrder κ n, Large A r) ∧
      ∀ J, ∑ r ∈ Icc (firstOrder κ n) J, (r:ℝ)^(A+2) * Real.exp (-(r:ℝ)^δ) ≤
        Real.exp (-((n:ℝ)^κ)^(δ/2)) := by
  obtain ⟨r₀, hr₀⟩ := (large A).exists_forall_of_atTop
  filter_upwards [(Joint.first_large hκ).eventually_ge_atTop r₀,
    Joint.sum_exp hκ (A+2) (half_pos hδ) (half_lt_self hδ)] with n hn hs
  exact ⟨fun r hr => hr₀ r (hn.trans hr), hs⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Start
end
