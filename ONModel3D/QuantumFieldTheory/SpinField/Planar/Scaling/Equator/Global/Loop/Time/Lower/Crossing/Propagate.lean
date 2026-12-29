module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Crossing.Disk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Propagate exponential agreement from one disk to compact subsets of a connected domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Crossing

open Set Filter Metric Real
open scoped Topology

variable {ι : Type*} {V : Filter ι} {r : ι → ℝ} {F G : ι → ℂ → ℂ}
    {U D E K : Set ℂ} {c : ℂ} {a b : ℝ}

def Slow (V : Filter ι) (r : ι → ℝ) (F : ι → ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in V, ∀ z ∈ U, ‖F i z‖ ≤ exp (ε * r i)

def Fast (V : Filter ι) (r : ι → ℝ) (F : ι → ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in V, ∀ z ∈ U, ‖F i z‖ ≤ exp (-δ * r i)

theorem Slow.mono (h : Slow V r F D) (hsub : E ⊆ D) : Slow V r F E :=
  fun ε he => (h ε he).mono fun _ hi _ hz => hi _ (hsub hz)

theorem Fast.mono (h : Fast V r F D) (hsub : E ⊆ D) : Fast V r F E := by
  obtain ⟨δ,hδ,he⟩ := h
  exact ⟨δ,hδ,he.mono fun _ hi _ hz => hi _ (hsub hz)⟩

theorem Fast.union (hr : Tendsto r V atTop) (h : Fast V r F D) (h' : Fast V r F E) :
    Fast V r F (D ∪ E) := by
  obtain ⟨δ,hδ,he⟩ := h
  obtain ⟨γ,hγ,hg⟩ := h'
  refine ⟨min δ γ,lt_min hδ hγ,?_⟩
  filter_upwards [he,hg,hr.eventually_ge_atTop 0] with i hi hj hi₀ z hz
  rcases hz with hz|hz
  · exact (hi z hz).trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hi₀))
  · exact (hj z hz).trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hi₀))

theorem Fast.disk (ha : 0 < a) (hb : 0 < b) (h : Fast V r F (ball c a))
    (hs : Slow V r F (ball c b)) (hf : ∀ᶠ i in V, DifferentiableOn ℂ (F i) (ball c b)) :
    Fast V r F (ball c (b/4)) := by
  obtain ⟨δ,hδ,he⟩ := h
  obtain ⟨θ,_,ht,h⟩ := disk_interpolation hb ha
  have hp := sub_pos.mpr ht
  refine ⟨δ*(1-θ)^2,by positivity,?_⟩
  filter_upwards [he,hs (δ*(1-θ)) (by positivity),hf] with i hi hj hd z hz
  refine (h hd hi hj z hz).trans_eq ?_
  congr 1
  ring

theorem Fast.propagate (hr : Tendsto r V atTop) (hu : IsOpen U) (hc : IsPreconnected U)
    (hs : Slow V r F U) (hf : ∀ᶠ i in V, DifferentiableOn ℂ (F i) U)
    (hz : c ∈ U) (ha : 0 < a) (h : Fast V r F (ball c a))
    (hk : IsCompact K) (hku : K ⊆ U) : Fast V r F K := by
  let S := {z : ℂ | ∃ d : ℝ, 0 < d ∧ Fast V r F (ball z d)}
  have ho : IsOpen S := by
    apply Metric.isOpen_iff.mpr
    rintro x ⟨d,hd,hx⟩
    refine ⟨d,hd,fun y hy => ?_⟩
    obtain ⟨e,he,he'⟩ := exists_ball_subset_ball hy
    exact ⟨e,he,hx.mono he'⟩
  have huS : U ⊆ S := by
    refine hc.subset_of_closure_inter_subset ho ⟨c,hz,a,ha,h⟩ ?_
    rintro x ⟨hx,hxu⟩
    obtain ⟨d,hd,hsub⟩ := Metric.isOpen_iff.mp hu x hxu
    obtain ⟨y,⟨e,he,hy⟩,hxy⟩ := Metric.mem_closure_iff.mp hx (d/16) (by positivity)
    have hh : ball y (d/2) ⊆ U :=
      (ball_subset_ball' (by rw [dist_comm]; linarith : d/2+dist y x ≤ d)).trans hsub
    have hh' := hy.disk he (half_pos hd) (hs.mono hh) (hf.mono fun _ hf => hf.mono hh)
    exact ⟨d/16,by positivity,hh'.mono (ball_subset_ball' (by linarith))⟩
  refine hk.induction_on (p := Fast V r F) ⟨1,one_pos,.of_forall (by simp)⟩
    (fun _ _ hsub h => h.mono hsub) (fun _ _ => Fast.union hr) ?_
  intro x hx
  obtain ⟨d,hd,h⟩ := huS (hku hx)
  exact ⟨_,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hd),h⟩

end Crossing

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
