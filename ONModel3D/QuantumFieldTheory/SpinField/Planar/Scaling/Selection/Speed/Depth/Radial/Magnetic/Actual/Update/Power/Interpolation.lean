module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane.Interpolation

/-! Extract a coefficient of an arbitrary module-valued polynomial
from finitely many real evaluations, with no topology on its range. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power

open Finset Polynomial
open scoped Classical

variable {E F : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {m d j : ℕ} {I : Type} [Fintype I]

def weight (m k i : ℕ) := (Lagrange.basis (range (m+1)) (fun j => (j:ℝ)) i).coeff k

def extract (m k : ℕ) (f : ℝ → E) : E := ∑ i ∈ range (m+1), weight m k i • f i

theorem weight_power (hj : j ≤ m) (k : ℕ) :
    ∑ i ∈ range (m+1), weight m k i * (i:ℝ)^j = if j = k then 1 else 0 := by
  have hd : ((X:Polynomial ℝ)^j).degree < ((range (m+1)).card : WithBot ℕ) := by
    rw [card_range,degree_X_pow]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hj)
  have he := Lagrange.eq_interpolate
    (show Set.InjOn (fun i : ℕ => (i:ℝ)) (range (m+1)) from Nat.cast_injective.injOn) hd
  rw [Lagrange.interpolate_apply] at he
  have hec : ((X:Polynomial ℝ)^j).coeff k = if j = k then 1 else 0 := by simp only [coeff_X_pow,eq_comm]
  rw [← hec,he,finsetSum_coeff]
  refine sum_congr rfl fun i _ => ?_
  rw [coeff_C_mul,eval_pow,eval_X,mul_comm]
  rfl

theorem extract_sum {r : I → ℕ} (hr : ∀ i, r i ≤ m) (u : I → E) (k : ℕ) :
    extract m k (fun t => ∑ i, t^r i • u i) = ∑ i with r i = k, u i := by
  simp only [extract,smul_sum,smul_smul]
  rw [sum_comm,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_smul,weight_power (hr i)]
  split <;> simp

theorem Form.expand {p : E → F} (h : Form d p) (v : I → E) (r : I → ℕ) :
    ∃ L : (Fin d → I) → F, ∀ t : ℝ,
      p (∑ i, t^r i • v i) = ∑ w, t^(∑ j, r (w j)) • L w := by
  obtain ⟨L,hL⟩ := h v
  refine ⟨L,fun t => ?_⟩
  rw [hL]
  simp only [Finset.prod_pow_eq_pow_sum]

theorem recover {f : ℝ → E} {r : I → ℕ} (hr : ∀ i, r i ≤ m)
    (u : I → E) (hf : ∀ t, f t = ∑ i, t^r i • u i) (t : ℝ) :
    f t = ∑ k ∈ range (m+1), t^k • extract m k f := by
  have hc (k : ℕ) : extract m k f = ∑ i with r i = k, u i := by
    rw [funext hf,extract_sum hr]
  rw [hf,← sum_fiberwise_of_maps_to (s := univ) (t := range (m+1)) (g := r)
    (fun i _ => mem_range.mpr (Nat.lt_succ_of_le (hr i)))]
  refine sum_congr rfl fun k _ => ?_
  rw [hc,smul_sum]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power
end
