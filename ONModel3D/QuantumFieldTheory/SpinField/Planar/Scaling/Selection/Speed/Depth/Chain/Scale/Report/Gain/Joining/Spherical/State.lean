module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window.Approximate
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Transfer the window contraction to point words by duality. Approximation is at a fixed radius, so the shrinking mollifier costs no uniform bound in the probability space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

open Multiple.Expansion.Window QFTInfra.CFT
open Stress.Insertion.Radial (Good state scaled energy scaled_inner energy_pos BoundedOrbit)
open Stress.Shear.Net.Window (radial_eq)

variable {n : ℕ} {x : Config 2 n} {r : Spacing}

private theorem scale_integral (F : Config 2 n → ℝ) (r : Spacing) :
    (∫ y, F y) = ∫ y : Config 2 n, r.val^(3*n) * F (r.val • y) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Config 2 n)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin n => (volume : Measure (Point 2)))
  have hd : Module.finrank ℝ (Config 2 n) = 3*n := by
    change Module.finrank ℝ (Fin n → Point 2) = 3*n
    rw [Module.finrank_pi_fintype]
    simp [Point,Nat.mul_comm]
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume F r.val
    (hR := r.property.le),hd,← smul_eq_mul,smul_inv_smul₀ (pow_ne_zero _ r.property.ne')]

theorem dual_scale (hc : (magneticExtension K).IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    (hx : Good x) {f : Fin n → RealTest} (hf : Valid f) (hr : r.val ≤ 1) :
    ⟪scaled (magneticExtension K) Δ l x r.val,window (magneticExtension K) Δ l f⟫ =
      ⟪state (magneticExtension K) Δ l x,window (magneticExtension K) Δ l (placeTest Δ r 0 ∘ f)⟫ := by
  let w : Word := ⟨n,l,f,hf⟩
  have hv : Valid (placeTest Δ r 0 ∘ f) := scaled_valid w Δ hr
  rw [inner_window hc l hf,inner_window hc l hv]
  conv_rhs => rw [scale_integral _ r]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [Function.comp_apply,Pi.smul_apply,placeTest_zero,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  by_cases hy : (∏ i, f i (y i)) = 0
  · rw [hy,zero_mul,mul_zero,zero_mul,mul_zero]
  have hg := hf.good (x := y) (fun i => subset_tsupport _
    (Finset.prod_ne_zero_iff.mp hy i (Finset.mem_univ _)))
  have he := scaled_inner hc l hx l hg r.property hr one_pos le_rfl
  rw [Insertion.Radial.scaled_one,Insertion.Radial.scaled_one,mul_one] at he
  conv_rhs at he => rw [scaled,real_inner_smul_right]
  have hpow : r.val^(3*n) * (r.val ^ (Δ-3))^n = energy Δ n r.val := by
    rw [pow_mul,← mul_pow,← Real.rpow_natCast r.val 3,← Real.rpow_add r.property,
      show ((3:ℕ):ℝ) + (Δ-3) = Δ by push_cast; ring]
    rfl
  rw [he,← hpow]
  ring

private theorem state_closed {G : ScalarStressKernel 2 (Fin 2)}
    (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2) (hx : Good x)
    {A : Set (Insertion.Radial.Space G Δ)} (ha : IsClosed A)
    (hw : ∀ f, Valid f → window G Δ l f ∈ A) : state G Δ l x ∈ A := by
  rw [← ha.closure_eq,Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨f,hf,hd⟩ := approximate hc l hx hε
  exact ⟨window G Δ l f,hw f hf,by rw [dist_comm]; exact hd⟩

private theorem norm_of_read {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V y : E} {a C : ℝ} (ha : 0 < a) (he : V = a • y)
    (h : ⟪V,y⟫ ≤ C * ‖y‖) (hC : 0 ≤ C) : ‖V‖ ≤ C := by
  have hv : ⟪V,V⟫ ≤ C * ‖V‖ := by
    conv_lhs => rhs; rw [he]
    conv_rhs => rw [he]
    rw [real_inner_smul_right,norm_smul,Real.norm_of_nonneg ha.le,mul_left_comm C]
    exact mul_le_mul_of_nonneg_left h ha.le
  rw [real_inner_self_eq_norm_sq,sq] at hv
  rcases (norm_nonneg V).eq_or_lt with hz | hz
  · exact hz.symm.trans_le hC
  exact (mul_le_mul_iff_left₀ hz).mp hv

variable (hm : Collision.HasProducts Q) (h : RepresentsCompactMoments Q K)
    (hl : ConformalLaw Q Δ) (hc : (magneticExtension K).IsConformal (fun _ => Δ))

include hm h hl hc

private theorem test_bound (l : Fin n → Fin 2) (hx : Good x) (hr : r.val ≤ 1)
    {f : Fin n → RealTest} (hf : Valid f) :
    ⟪scaled (magneticExtension K) Δ l x r.val,window (magneticExtension K) Δ l f⟫ ≤ ‖state (magneticExtension K) Δ l x‖ * ‖window (magneticExtension K) Δ l f‖ := by
  rw [dual_scale hc l hx hf hr]
  refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  let w : Word := ⟨n,l,f,hf⟩
  have hw := word_shrink hm h hl hc w hr
  rw [radial_eq hc (scaled_valid w Δ hr),radial_eq hc (show w.block.valid from hf)] at hw
  exact hw

theorem state_bound (l : Fin n → Fin 2) (hx : Good x) (hr : r.val ≤ 1) :
    ‖scaled (magneticExtension K) Δ l x r.val‖ ≤ ‖state (magneticExtension K) Δ l x‖ := by
  let V := scaled (magneticExtension K) Δ l x r.val
  let A : Set (Hall K Δ) := {v | ⟪V,v⟫ ≤ ‖state (magneticExtension K) Δ l x‖ * ‖v‖}
  have ha : IsClosed A :=
    isClosed_le (continuous_const.inner continuous_id) (continuous_const.mul continuous_norm)
  have hy : state (magneticExtension K) Δ l (r.val • x) ∈ A :=
    state_closed hc l (hx.shrink r.property hr) ha
      (fun _ hf => test_bound hm h hl hc l hx hr hf)
  exact norm_of_read (y := state (magneticExtension K) Δ l (r.val • x))
    (energy_pos Δ n r.property) rfl hy (norm_nonneg _)

theorem orbit_bound : BoundedOrbit (magneticExtension K) Δ := by
  intro n l x hx
  exact ⟨‖state (magneticExtension K) Δ l x‖,fun t ht ht' => state_bound hm h hl hc l hx (r := ⟨t,ht⟩) ht'⟩

theorem of_field : Data Q K Δ :=
  ⟨hm,h,hl,hc,orbit_bound hm h hl hc⟩

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
