module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation.Source
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation.Moment

/-! A finite magnetic degree bound for any list of inserted legs. The same estimate applies after scaling the inserted coefficients by arbitrary field units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation

open Polynomial Filter Set
open scoped Topology
open Complex (I)
open StatisticalMechanics.LeeYang
open Pole (Resolves blade)
variable {p q u : ℝ[X]} {d n k : ℕ} {s t r R A B : ℝ} {z : ℂ}

open MvPolynomial (affineLineRestriction)
variable {J : Type*} [Fintype J] {N : ℕ+} {i : Fin N}
  {P : MvPolynomial (Axis J N) ℝ} {e w x : Axis J N → ℝ}

open MeasureTheory

theorem inserted [Nonempty J] {H : (J → Spin N) → ℝ} (h : Admits i H) (he : e ∈ causal J i)
    {l : List (Axis J N → ℝ)} (hl : ∀ w ∈ l, w ∈ causal J i) (h₀ : 0 < l.length) :
    Bounded l.length (sectionCoeff H i e []) (sectionCoeff H i e l) := by
  obtain ⟨hc,x,P,M,r,_,hs,hr⟩ := h
  let K (σ) := H σ + r
  have ha (j) : sectionCoeff H i e j = sectionCoeff K i e j := by
    funext n;rw [sectionCoeff,sectionCoeff,show K = (fun σ => H σ+r) from rfl,mean_add_const]
  rw [ha [],ha l]
  have hn : ∀ᶠ m in atTop, MvPolynomial.eval x (P m) ≠ 0 := by
    have ht : Tendsto (fun m => (MvPolynomial.eval x (P m):ℂ)) atTop (𝓝 (partition K:ℂ)) := by
      simpa only [integral_complex_ofReal,partition,K] using hr.tendsto
    exact (ht.eventually_ne (Complex.ofReal_ne_zero.mpr (partition_pos (hc.add_const r)).ne')).mono
      (fun _ h => Complex.ofReal_ne_zero.mp h)
  refine pass (tendsto_section (hc.add_const r) hr he.1 (by simp))
    (tendsto_section (hc.add_const r) hr he.1 (fun v hv => (hl v hv).1)) ?_
  filter_upwards [eventually_gt_atTop 0,hn,(tendsto_level J).eventually
    (eventually_ge_atTop l.length)] with m hm hx hd
  exact (show StableAt i (level J m) (P m) from hs m hm).closed he hl h₀ hd hx

theorem jet_scale (a b : ℕ → ℝ) (s : ℝ) (n : ℕ) :
    jet a (fun j => s*b j) n = s * jet a b n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [jet_eq,jet_eq a b,mul_sub,Finset.mul_sum]
    refine congrArg (s * b n - ·) (Finset.sum_congr rfl fun j hj => ?_)
    rw [ih j (Finset.mem_range.mp hj),mul_assoc]

theorem Bounded.scale {a b : ℕ → ℝ} (h : Bounded k a b) (s : ℝ) :
    Bounded k a (fun j => s * b j) := by
  intro n hn R hr hr' hR
  have he : size a (fun j => s*b j) (n+1) = |s| * size a b (n+1) := by
    simp only [size,jet_scale,abs_mul,Finset.mul_sum]
  rw [he,jet_scale,abs_mul,mul_left_comm R,mul_left_comm (4*14^k+2^k)]
  exact mul_le_mul_of_nonneg_left (h n hn R hr hr' hR) (abs_nonneg _)

theorem finite_order {ι : Type*} {f : Filter ι} [f.NeBot] {a b : ℕ → ℝ} {x y : ι → ℕ → ℝ}
    (ha : Tendsto x f (𝓝 a)) (hb : Tendsto y f (𝓝 b))
    (he : ∀ᶠ j in f, Bounded k (x j) (y j)) (h4 : powerSum a 3 = 0) (hn : k < n) :
    jet a b n = 0 := (pass ha hb he).vanish h4 hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation
end
