module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Highest.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Highest.Ranked
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Highest.Identity

/-! The highest surviving charge fixes the one-leg coefficient.
First take the selected outward return, then approach the origin
from the open half-space facing the other endpoint. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg

open Collision Filter QFTInfra.Foundation
open Pole (ends tip inward)
open List (replicate)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {q : Cycle} {k d : ℕ}

theorem high_far (h : Selected ν S z μ Δ q) (P : List Bool) {k : ℕ} (he : P.length = k) :
    Tendsto (fun a => high q.main ν z Δ a P (replicate k true)) (cone q) (𝓝 (unitReading μ k : ℂ)) := by
  subst k
  unfold high
  exact tendsto_ranked_remote h ends true P (L := cone q) (R := Prod.snd) (v := Prod.fst)
    (t := fun a => (powerKernel Δ 0 a.1)⁻¹) (cone_snd q)

theorem high_pair (h : Selected ν S z μ Δ q) (i j : Bool) :
    ∃ C : ℝ, ∀ᶠ a in cone q, (high q.main ν z Δ a [i] [j]).re ≤ C := by
  obtain ⟨c,hc⟩ : ∃ c : ℂ, Tendsto (fun a => high q.main ν z Δ a [i] [j]) (cone q) (𝓝 c) := by
    cases j
    · cases i
      · exact ⟨0, high_other q h.toSample⟩
      · exact ⟨1, high_near q h.toSample⟩
    · exact ⟨unitReading μ 1, high_far h [i] (k := 1) rfl⟩
  exact ⟨c.re + 1, ((Complex.continuous_re.tendsto _).comp hc).eventually_le_const
    (lt_add_one _)⟩

theorem far_highest (h : Selected ν S z μ Δ q)
    (hd : Terminal.Degree (unitReading μ) (k+1)) (hk : 2 ≤ k+1) :
    Tendsto (fun a : Point 2 × ℝ => far q.main ν z Δ k a.1 a.2)
      (cone q) (𝓝 (2 * (1 - ((k+1:ℕ) : ℝ)⁻¹) * unitReading μ (k+1))) := by
  rw [tendsto_iff_ultrafilter]
  intro U hU
  obtain ⟨F,hF,ht⟩ := Stable.cluster U ((high_result q h.toRegular h.grid).filter_mono hU)
    (fun i j => by
      obtain ⟨C,hC⟩ := high_pair h i j
      exact ⟨C,hC.filter_mono hU⟩)
  have hconst (p : List Bool) (he : p.length = k+1) :
      F p (replicate (k+1) true) = (unitReading μ (k+1) : ℂ) :=
    tendsto_nhds_unique (ht _ _) ((high_far h p he).mono_left hU)
  have hz (i) : F (replicate (k+1+1) i) (false::replicate (k+1) true) = 0 :=
    tendsto_nhds_unique_of_eventuallyEq (ht _ _) tendsto_const_nhds
      ((high_zero q h.toSample hd i).filter_mono hU)
  have hx := tendsto_nhds_unique (ht [true] [false]) ((high_near q h.toSample).mono_left hU)
  have hy := tendsto_nhds_unique (ht [false] [false]) ((high_other q h.toSample).mono_left hU)
  rw [← Pole.highest_identity hF hk (hd.positive _ le_rfl) hconst hz hx hy]
  have hr : Tendsto
      (fun a => Top.D (high q.main ν z Δ a) (false :: replicate (k+1) true) true false (k+1) 2)
      (U : Filter _) (𝓝 (Top.D F (false :: replicate (k+1) true) true false (k+1) 2)) :=
    (Complex.continuous_re.tendsto _).comp (ht _ _)
  exact hr.congr fun a => high_two q.main ν z Δ k a

theorem highest (h : Selected ν S z μ Δ q)
    (hd : Terminal.Degree (unitReading μ) d) (hk : 2 ≤ d) :
    Tendsto (leg q.main ν z Δ tip) inward (𝓝 (2 * (1 - (d:ℝ)⁻¹))) := by
  cases d with
  | zero => omega
  | succ k =>
    apply tendsto_of_cone q
    have hb := (hd.positive _ le_rfl).ne'
    have h₁ := far_highest h hd hk
    have h₂ := (far_compare h k).mono_left (cone_le q)
    have hr := (h₁.sub h₂).div_const (unitReading μ (k+1))
    rw [sub_zero,mul_div_cancel_right₀ _ hb] at hr
    refine hr.congr fun a => ?_
    rw [sub_sub_cancel,mul_div_cancel_left₀ _ hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg
