module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Retained
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One fixed geometric budget works for every finite terminal
height. Only the test size and starting rate enter the amplification,
so one can take the limit at fixed test size first. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision

open Finset
open Shield.Frontier.Letter
open Real (exp)
open scoped Classical

open Filter
open UniqueCFT.Report (Law)
open scoped Topology

variable {X : Type} {R : Register X} {B C η δ x z : ℝ} {L n k : ℕ}

def schedule (C δ : ℝ) (j : ℕ) := C*δ*(1/2)^j

theorem scheduled (n : ℕ) (hk : 0 < k) (hC : 0 ≤ C) (hδ : 0 < δ) (hη : 0 < η)
    (hc : 2*L*C*η ≤ 1) :
    remaining L (η/(k*δ)) (schedule C δ) 0 n * k ≤ 1 := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  rw [remaining,← range_eq_Ico,sum_mul]
  calc
    _ = (L*C*η) * ∑ i ∈ range n, (1/(2:ℝ))^i := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      unfold schedule
      field_simp
    _ ≤ (L*C*η) * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le n) (by positivity)
    _ = 2*L*C*η := by ring
    _ ≤ 1 := hc

theorem Layer.launch (h : Layer B L n (schedule C δ) 0 R x z)
    (hk : 0 < k) (hC : 0 ≤ C) (hδ : 0 < δ) (hη : 0 < η)
    (hc : 2*L*C*η ≤ 1) (hs : ∑ i ∈ range n, (R.stops i).card ≤ k) :
    Stopped B (η/(k*δ)) k (remaining L (η/(k*δ)) (schedule C δ) 0 n) x z := by
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k from hk)
  refine h.stopped (fun _ => by unfold schedule; positivity) (by positivity) ?_ ?_
  · refine (le_mul_of_one_le_right ?_ hk').trans (scheduled n hk hC hδ hη hc)
    unfold remaining schedule
    exact sum_nonneg fun _ _ => by positivity
  · rw [R.first]
    exact hs

theorem retained_of_layers {A : Type} [Fintype A] {p q : Law A}
    {ι : Type*} {l : Filter ι} [l.NeBot] (X : Type)
    (hk : 0 < k) (hC : 0 ≤ C) (hδ : 0 < δ) (hη : 0 < η) (hc : 2*L*C*η ≤ 1)
    (h : ∀ f : A → ℝ, (∀ z, |f z| ≤ 1) →
      ∃ x z : ι → ℝ, Tendsto x l (𝓝 (p.mean f)) ∧ Tendsto z l (𝓝 (q.mean f)) ∧
        ∀ᶠ i in l, ∃ n : ℕ, ∃ R : Register X, (∑ j ∈ range n, (R.stops j).card) ≤ k ∧
          Layer B L n (schedule C δ) 0 R (x i) (z i)) :
    Retained p q k B (η/(k*δ)) := by
  apply retained_of_limit (l := l)
  intro f hf
  obtain ⟨x,z,hx,hz,he⟩ := h f hf
  let good (i : ι) (t : ℝ) := t*k ≤ 1 ∧ Stopped B (η/(k*δ)) k t (x i) (z i)
  have hg : ∀ᶠ i in l, ∃ t, good i t := by
    filter_upwards [he] with i hi
    obtain ⟨n,R,hs,hr⟩ := hi
    exact ⟨_,scheduled n hk hC hδ hη hc,hr.launch hk hC hδ hη hc hs⟩
  refine ⟨x,z,fun i => if h : ∃ t, good i t then h.choose else 0,hx,hz,?_⟩
  filter_upwards [hg] with i hi
  rw [dite_eq_left hi]
  exact hi.choose_spec

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision
end
