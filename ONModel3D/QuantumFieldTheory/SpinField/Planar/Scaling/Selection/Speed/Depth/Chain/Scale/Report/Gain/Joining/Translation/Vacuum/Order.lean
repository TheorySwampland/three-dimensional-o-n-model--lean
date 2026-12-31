module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Analytic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A connected vacuum correction can only contribute at or above the total order of its constituent objects. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum

open Reference Finset Logarithm
open Real (exp)
open Reference.Gas (difference)
open scoped Classical Topology

open Metric Filter
open scoped Topology

theorem vanishing {f : ℂ → ℂ} {s : ℝ} {q k : ℕ} (hs : 0 < s)
    (hf : DifferentiableOn ℂ f (ball 0 s))
    (hb : ∀ r : ℝ, 0 < r → r < s → r ≤ 1 → ∀ z ∈ sphere (0:ℂ) r, ‖f z‖ ≤ 2*r^q)
    (hk : k < q) : iteratedDeriv k f 0 = 0 := by
  have he : Tendsto (fun r : ℝ => (k.factorial:ℝ)*2*r^(q-k)) (𝓝[>] 0) (𝓝 0) := by
    have ht := ((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0)).pow (q-k)).const_mul ((k.factorial:ℝ)*2)
    simpa only [id_eq,zero_pow (Nat.sub_pos_of_lt hk).ne',mul_zero] using ht
  refine norm_le_zero_iff.mp (ge_of_tendsto he ?_)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hs).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with r h₀ hr h₁
  have hp : 0 < r := h₀
  refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hp
    (hf.diffContOnCl_ball (closedBall_subset_ball hr)) (hb r hp hr h₁.le)).trans_eq ?_
  simp only [pow_sub₀ _ hp.ne' hk.le,div_eq_mul_inv,mul_assoc]

variable {I : Type*} {G : Gas I} {s t : Finset I} {w A : I → ℝ}
    {rank : I → ℕ} {a : ℂ → I → ℂ} {δ : ℝ} {d : I → ℕ}

theorem order (h : G.Small (fun i => 2*A i) w s) (hr : Set.InjOn rank ↑s)
    (hδ : 0 < δ) (h₁ : δ ≤ 1)
    (ha : ∀ z ∈ ball (0:ℂ) δ, ∀ i ∈ s, AnalyticAt ℂ (fun u => a u i) z)
    (hb : ∀ z ∈ ball (0:ℂ) δ, ∀ i ∈ s, ‖a z i‖ ≤ A i * ‖z‖^(d i))
    (ht : t ⊆ s) (hn : t.Nonempty) {k : ℕ} (hk : k < ∑ i ∈ t, d i) :
    iteratedDeriv k (fun z => correction G rank (a z) t) 0 = 0 := by
  refine vanishing hδ ?_ ?_ hk
  · intro z hz
    have hl : ‖z‖ ≤ 1 := (show ‖z‖ < δ by simpa using hz).le.trans h₁
    have hs : G.Small (a z) w s := h.mono fun i hi => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos zero_lt_two]
      exact (hb z hz i hi).trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
        ((mul_le_of_le_one_right (abs_nonneg _)
          (pow_le_one₀ (norm_nonneg z) hl)).trans
            (le_mul_of_one_le_left (abs_nonneg _) one_le_two)))
    exact (analytic hs rank ht (ha z hz)).differentiableAt.differentiableWithinAt
  intro r hr' hs h₁' z hz
  have hu := hb z (sphere_subset_ball hs hz)
  rw [show ‖z‖ = r by simpa [mem_sphere] using hz] at hu
  exact on_circle h hr' h₁' hu hr ht hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum
end
