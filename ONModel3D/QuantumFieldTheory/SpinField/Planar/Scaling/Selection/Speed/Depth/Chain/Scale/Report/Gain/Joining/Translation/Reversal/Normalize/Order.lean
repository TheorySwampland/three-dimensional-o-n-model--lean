module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Vanishing
import Mathlib.Tactic.Ring

/-! The analytic table with its support powers stripped can be used throughout the disk. Before stripping, each coefficient only sees its active supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize

open Reference Finset Filter Metric
open scoped Classical Topology

variable {U : Finset Site} {t : ℂ} {s : ℝ}
    {D : ℂ → ℂ} {a : ℝ → ℂ} {u : ℝ → Finset Site → ℂ}
    {G L : ℂ → Finset Site → ℂ}

variable {X : Finset Site} {i : ℕ} {C : ℝ}

def strip (G : ℂ → Finset Site → ℂ) (z : ℂ) (X : Finset Site) :=
  unweight (fun t => G t X) X.card z

theorem Represents.strip (h : Represents U s a D G) (ht : t ∈ ball (0:ℂ) s) :
    Local t U (Normalize.strip G) :=
  fun X hx => unweight_analytic (h.table t ht X hx) X.card

theorem Represents.restores (h : Represents U s a D G) (hs : 0 < s)
    (hp : ∀ X ⊆ U, ∃ C : ℝ, ∀ᶠ x : ℝ in 𝓝[≠] 0, ‖G x X‖ ≤ C * ‖x‖^X.card) (t : ℂ) :
    Restores U t G (Normalize.strip G t) := by
  intro X hX
  obtain ⟨C,hC⟩ := hp X hX
  exact congrFun (unweight_eq (h.table 0 (mem_ball_self hs) X hX) hC) t

theorem Represents.order (h : Represents U s a D G) (hs : 0 < s)
    (hX : X ⊆ U) (hp : ∀ᶠ x : ℝ in 𝓝[≠] 0, ‖G x X‖ ≤ C * ‖x‖^X.card)
    (hi : i < X.card) :
    coeff (fun z => G z X) i = 0 :=
  silent_coeff (h.table 0 (mem_ball_self hs) X hX) hp hi

theorem order_bound
    (hp : ∀ᶠ x : ℝ in 𝓝[≠] 0, G x X = (x:ℂ)^X.card * (u x X / a x))
    (ha : ∀ᶠ x : ℝ in 𝓝[≠] 0, 1/2 < (a x).re)
    (hu : ∀ᶠ x : ℝ in 𝓝[≠] 0, ‖u x X‖ ≤ C) :
    ∀ᶠ x : ℝ in 𝓝[≠] 0, ‖G x X‖ ≤ (2*C) * ‖x‖^X.card := by
  filter_upwards [hp,ha,hu] with x hx hn hm
  have hn' : 1/2 ≤ ‖a x‖ := (hn.trans_le (Complex.re_le_norm _)).le
  rw [hx,norm_mul,norm_div,norm_pow,Complex.norm_real,mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((div_le_div₀ ((norm_nonneg _).trans hm) hm (by norm_num : (0:ℝ) < 1/2) hn').trans_eq
      (by ring)) (pow_nonneg (norm_nonneg _) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize
end
