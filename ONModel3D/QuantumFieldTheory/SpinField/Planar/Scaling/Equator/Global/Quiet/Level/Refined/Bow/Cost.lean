module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Bounds
import Mathlib.Tactic.Linarith

/-! Add slice bounds before choosing measurable representatives.
Each estimate can use its own majorant on the same latitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow

open Filter MeasureTheory Real Set
open Latitude (widths belt)
open Loop (patch)

namespace Bounds

variable {a b C : ℝ} {f g : ℝ × ℝ → ℝ}

theorem weaken (h : Bounds a f) (ha : a ≤ b) : Bounds b f := by
  intro θ hθ
  obtain ⟨u,hu,hv,he⟩ := h θ hθ
  exact ⟨u,hu,hv.trans ha,he⟩

theorem mono (h : Bounds a f) (he : ∀ θ ∈ belt, ∀ᵐ r : ℝ ∂volume.restrict widths,
    |g (θ,r)| ≤ |f (θ,r)|) : Bounds a g := by
  intro θ hθ
  obtain ⟨u,hu,hv,hw⟩ := h θ hθ
  refine ⟨u,hu,hv,?_⟩
  filter_upwards [he θ hθ,hw] with r hr hu'
  exact hr.trans hu'

theorem congr (h : Bounds a f) (he : ∀ z ∈ patch, g z = f z) : Bounds a g := by
  refine h.mono fun θ hθ => ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := (49/100:ℝ)) (b := 52/100))]
    with r hr
  exact (congrArg abs (he (θ,r) ⟨hθ,hr⟩)).le

theorem zero (f : ℝ × ℝ → ℝ) (hz : ∀ z ∈ patch, f z = 0) : Bounds 0 f := by
  have h : Bounds 0 (fun _ => 0) :=
    fun _ _ => ⟨fun _ => 0,integrableOn_zero,by simp,.of_forall fun _ => by simp⟩
  exact h.congr hz

theorem add (h : Bounds a f) (k : Bounds b g) : Bounds (a+b) (fun z => f z+g z) := by
  intro θ hθ
  obtain ⟨u,hu,hv,hw⟩ := h θ hθ
  obtain ⟨v,hv',hu',hw'⟩ := k θ hθ
  refine ⟨fun r => u r+v r,hu.add hv',?_,?_⟩
  · rw [integral_add hu hv']
    exact add_le_add hv hu'
  filter_upwards [hw,hw'] with r hr hs
  exact (abs_add_le _ _).trans (add_le_add hr hs)

theorem neg (h : Bounds a f) : Bounds a (fun z => -f z) :=
  h.mono fun _ _ => .of_forall fun _ => by rw [abs_neg]

theorem sub (h : Bounds a f) (k : Bounds b g) : Bounds (a+b) (fun z => f z-g z) :=
  (h.add k.neg).congr fun _ _ => sub_eq_add_neg _ _

theorem scale (h : Bounds a f) (hc : 0 ≤ C) : Bounds (C*a) (fun z => C*f z) := by
  intro θ hθ
  obtain ⟨u,hu,hv,hw⟩ := h θ hθ
  refine ⟨fun r => C*u r,hu.const_mul C,?_,?_⟩
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hv hc
  filter_upwards [hw] with r hr
  rw [abs_mul,abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left hr hc

theorem sum {ι : Type*} (s : Finset ι) {u : ι → ℝ × ℝ → ℝ} (h : ∀ i ∈ s, Bounds a (u i)) :
    Bounds (s.card*a) (fun z => ∑ i ∈ s, u i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty,Nat.cast_zero,zero_mul,Finset.sum_empty]
    exact zero _ fun _ _ => rfl
  | @insert i s hi ih =>
    have hh := (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact hh.congr fun _ _ => Finset.sum_insert hi

end Bounds

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow
end
