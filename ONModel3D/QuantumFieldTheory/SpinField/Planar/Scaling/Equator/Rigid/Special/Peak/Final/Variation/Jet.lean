module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Remainder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Approximate a scalar reading by a power series to a prescribed finite order.
The radius is fixed and the same price pays for the coefficients and the error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation

open Source.Expansion
open Real Filter Finset
open scoped Topology

variable {K B r t h E : ℝ} {n : ℕ} {f g : ℝ → ℝ}

def Jet (n : ℕ) (K : ℝ) (f : ℝ → ℝ) :=
  ∃ p : ℝ → ℝ, Series K p ∧ ∀ t : ℝ, |t| ≤ 1/2 → |f t - p t| ≤ K*|t|^n

namespace Jet

theorem of_series (h : Series K f) : Jet n K f := by
  refine ⟨_,h,fun t _ => ?_⟩
  simpa using mul_nonneg h.nonneg (pow_nonneg (abs_nonneg t) n)

theorem nonneg (u : Jet n K f) : 0 ≤ K := u.choose_spec.1.nonneg

theorem mono (u : Jet n K f) (h : K ≤ B) : Jet n B f :=
  ⟨_,u.choose_spec.1.mono h,fun t ht => (u.choose_spec.2 t ht).trans
    (mul_le_mul_of_nonneg_right h (by positivity))⟩

theorem congr (u : Jet n K f) (h : ∀ t, |t| ≤ 1/2 → f t = g t) : Jet n K g :=
  ⟨_,u.choose_spec.1,fun t ht => h t ht ▸ u.choose_spec.2 t ht⟩

theorem add (u : Jet n K f) (v : Jet n B g) : Jet n (K+B) (fun t => f t + g t) := by
  obtain ⟨p,hp,hu⟩ := u
  obtain ⟨q,hq,hv⟩ := v
  refine ⟨_,hp.add hq,fun t ht => ?_⟩
  rw [add_mul,show f t + g t - (p t + q t) = (f t - p t) + (g t - q t) by ring]
  exact (abs_add_le ..).trans (add_le_add (hu t ht) (hv t ht))

theorem sub (u : Jet n K f) (v : Jet n B g) : Jet n (K+B) (fun t => f t - g t) := by
  obtain ⟨p,hp,hu⟩ := u
  obtain ⟨q,hq,hv⟩ := v
  refine ⟨_,hp.sub hq,fun t ht => ?_⟩
  rw [add_mul,show f t - g t - (p t - q t) = (f t - p t) - (g t - q t) by ring]
  exact (abs_sub ..).trans (add_le_add (hu t ht) (hv t ht))

theorem scale (u : Jet n K f) (r : ℝ) : Jet n (|r| *K) (fun t => r*f t) := by
  obtain ⟨p,hp,hu⟩ := u
  refine ⟨_,hp.scale r,fun t ht => ?_⟩
  rw [← mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hu t ht) (abs_nonneg _)

theorem narrow (u : Jet n K f) : Jet n K (fun t => f (t/2)) := by
  obtain ⟨p,hp,hu⟩ := u
  have hK := hp.nonneg
  refine ⟨_,hp.narrow,fun t ht => ?_⟩
  have hm : |t/2| ≤ |t| := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_self (abs_nonneg t) (by norm_num)
  exact (hu _ (hm.trans ht)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) hm n) hK)

theorem sum {ι : Type*} {s : Finset ι} {a : ι → ℝ} {F : ι → ℝ → ℝ}
    (u : ∀ i ∈ s, Jet n (a i) (F i)) :
    Jet n (∑ i ∈ s, a i) (fun t => ∑ i ∈ s, F i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact of_series ⟨fun _ => 0,by simp,fun t _ => by simp⟩
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (u i (mem_insert_self ..)).add (ih fun j hj => u j (mem_insert_of_mem hj))

end Jet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end
