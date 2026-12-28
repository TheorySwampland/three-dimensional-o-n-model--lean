module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Refresh
import Mathlib.Tactic.Ring

/-! # Comparison with finitely many ancestors by a telescoping tail -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Fixed.Shell.Slide (Local upper)
open QFTInfra.LatticeMaximalCorrelation (Normal shift incr shift_shift shift_sub shift_incr)
open scoped Topology

variable {ν : Collision.State} {X Y : Observable} {k l d : ℕ}
open Difference (step)

variable {u : ℕ → ℕ} {F : ℕ → Observable}

/-- Each late column is compared with an earlier one. The parent
indices tend to infinity. The error bound is the drop of a tail
budget, permitting arbitrary angular cancellations inside each update. -/
def Refinement (ν : Collision.State) (u : ℕ → ℕ) (F : ℕ → Observable) : Prop :=
  ∃ (p : ℕ → ℕ) (a : ℕ → ℝ), Tendsto p atTop atTop ∧ Tendsto a atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, p n < n ∧ u (p n) ≤ u n ∧ 0 ≤ a n ∧
      Adjustment ν (u n) (F n - F (p n)) (a (p n) - a n)

theorem Refinement.finite (h : Refinement ν u F)
    (hν : IsFreeBoundaryState betaChi ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ᶠ n in atTop, ∃ i < N, Adjustment ν (u n) (F n - F i) ε := by
  obtain ⟨p,a,hp,ha,h⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and ((ha.comp hp).eventually_le_const hε))
  have hrec (n : ℕ) (hn : N ≤ n) :
      ∃ i < N, Adjustment ν (u n) (F n - F i) (ε-a n) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      obtain ⟨⟨hl,hu,_,hv⟩,he⟩ := hN n hn
      rcases lt_or_ge (p n) N with ht|ht
      · exact ⟨p n,ht,hv.weaken (sub_le_sub he le_rfl)⟩
      obtain ⟨i,hi,hg⟩ := ih _ hl ht
      refine ⟨i,hi,?_⟩
      have hw := hv.add hν (hg.later hν hu)
      rw [sub_add_sub_cancel,show a (p n) - a n + (ε-a (p n)) = ε-a n by ring] at hw
      exact hw
  refine ⟨N,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨i,hi,hg⟩ := hrec n hn
  exact ⟨i,hi,hg.weaken (sub_le_self _ (hN n hn).1.2.2.1)⟩

theorem Refinement.zero {p : ℕ → ℕ} (hp : Tendsto p atTop atTop)
    (h : ∀ᶠ n in atTop, p n < n ∧ u (p n) ≤ u n ∧
      Adjustment ν (u n) (F n - F (p n)) 0) :
    Refinement ν u F := by
  refine ⟨p,fun _ => 0,hp,tendsto_const_nhds,?_⟩
  filter_upwards [h] with n hn
  exact ⟨hn.1,hn.2.1,le_rfl,by simpa using hn.2.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse
end
