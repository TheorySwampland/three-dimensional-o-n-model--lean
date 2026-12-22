module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation.Majorant

/-! A fourth-order shortage controls all high coefficients of an arbitrary nonnegative combination of inserted windows. Limits only require momentwise convergence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation

open Polynomial Filter Set
open scoped Topology
open Complex (I)
open StatisticalMechanics.LeeYang
open Pole (Resolves blade)
variable {p q u : ℝ[X]} {d n k : ℕ} {s t r R A B : ℝ} {z : ℂ}

variable {a b c : ℕ → ℝ}

def WindowBound (k : ℕ) (a b : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, k < n → ∀ R : ℝ, 1 ≤ R → 2*14^(2*k) ≤ R → 2*(a 1^2 - a 2) < R⁻¹^4 →
    R * |jet (pack a) (pack b) (2*n)| ≤ (4*14^(2*k)+2^(2*k)) * envelope a b (2*n)

theorem Bounded.window (h : Bounded (2*k) (pack a) (pack b)) (hb : 0 ≤ b) : WindowBound k a b := by
  intro n hn R hr hr' ht
  rw [← powers] at ht
  have he := h (2*n-1) (by omega) _ hr hr' ht
  rw [show 2*n-1+1 = 2*n by omega] at he
  exact he.trans (mul_le_mul_of_nonneg_left (envelope_bound _ hb _) (by positivity))

theorem WindowBound.scale (h : WindowBound k a b) (hs : 0 ≤ s) :
    WindowBound k a (fun j => s * b j) := by
  intro n hn R hr hr' hR
  rw [pack_scale,jet_scale,abs_mul,abs_of_nonneg hs,envelope_scale,mul_left_comm R,
    mul_left_comm (4*14^(2*k)+2^(2*k))]
  exact mul_le_mul_of_nonneg_left (h n hn R hr hr' hR) hs

theorem WindowBound.add (h : WindowBound k a b) (h' : WindowBound k a c) :
    WindowBound k a (b+c) := by
  intro n hn R hr hr' hR
  have hp : pack (b+c) = pack b + pack c := by
    funext i
    simp only [pack,Pi.add_apply,add_div,mul_add]
    split <;> simp
  rw [hp,jet_add,envelope_add,mul_add]
  refine (mul_le_mul_of_nonneg_left (abs_add_le ..) (one_pos.trans_le hr).le).trans ?_
  rw [mul_add]
  exact add_le_add (h n hn R hr hr' hR) (h' n hn R hr hr' hR)

theorem WindowBound.sum {ι : Type*} (S : Finset ι) {u : ι → ℕ → ℝ}
    (h : ∀ i ∈ S, WindowBound k a (u i)) :
    WindowBound k a (fun j => ∑ i ∈ S, u i j) := by
  classical
  have he : (fun j => ∑ i ∈ S, u i j) = ∑ i ∈ S, u i := by ext; simp
  rw [he]
  clear he
  induction S using Finset.induction_on with
  | empty =>
    have hh : WindowBound k a (fun _ => 0) := by
      intro n hn R hr hr' hR
      have hz : (fun _ : ℕ => (0:ℝ)) = (fun i => (0:ℝ) * a i) := by simp
      rw [hz,pack_scale,jet_scale,envelope_scale,zero_mul,abs_zero,mul_zero,zero_mul,mul_zero]
    rw [Finset.sum_empty]; exact hh
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem window_limit {ι : Type*} {f : Filter ι} [f.NeBot] {x y : ι → ℕ → ℝ}
    (ha : Tendsto x f (𝓝 a)) (hb : Tendsto y f (𝓝 b))
    (he : ∀ᶠ j in f, WindowBound k (x j) (y j)) (h4 : a 1^2 = a 2) (hn : k < n) :
    quotientTerm a b n = 0 := by
  suffices hz : jet (pack a) (pack b) (2*n) = 0 by rw [quotientTerm,hz,mul_zero]
  have hu := ha.prodMk_nhds hb
  let L := (4*14^(2*k)+2^(2*k))*envelope a b (2*n)
  have hs : ∀ᶠ R : ℝ in atTop, R * |jet (pack a) (pack b) (2*n)| ≤ L := by
    filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (2*14^(2*k))] with R hr hr'
    refine le_of_tendsto_of_tendsto
      ((((jet_cont (2*n)).tendsto _).comp ((pack_cont.tendsto a |>.comp ha).prodMk_nhds
        ((pack_cont.tendsto b).comp hb))).abs.const_mul R)
      (((envelope_cont (2*n)).continuousAt.tendsto.comp hu).const_mul _) ?_
    have ht := (((tendsto_pi_nhds.mp ha 1).pow 2).sub (tendsto_pi_nhds.mp ha 2)).const_mul 2
    have hlt : 2*(a 1 ^ 2-a 2) < R⁻¹^4 := by
      rw [h4,sub_self,mul_zero]; exact pow_pos (inv_pos.mpr (one_pos.trans_le hr)) _
    filter_upwards [he,ht.eventually (gt_mem_nhds hlt)] with t ht hv
    exact ht n hn R hr hr' hv
  by_contra hh
  obtain ⟨R,h₁,h₂⟩ := (hs.and (eventually_gt_atTop
    (L / |jet (pack a) (pack b) (2*n)|))).exists
  exact (not_lt_of_ge h₁) ((div_lt_iff₀ (abs_pos.mpr hh)).mp h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation
end
