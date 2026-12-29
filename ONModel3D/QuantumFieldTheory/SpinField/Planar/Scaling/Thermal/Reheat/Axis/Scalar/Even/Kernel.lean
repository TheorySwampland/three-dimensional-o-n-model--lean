module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even.Weight

/-! Shrinking the windows after fixing their relative scale yields
a connected estimate on actual separated kernels. The constant
uses only off-diagonal costs and stays bounded at all small scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even

open Critical Critical.Interaction Filter Collision QFTInfra.Foundation
open FirstZero (Label table)
open FirstZero.Ball (RealWord)
open scoped Topology

variable {S : LatticeFamily} {Q : FieldLaw 2} {Δ C t : ℝ} {n m : ℕ}
    {x : Config 2 n} {y : Config 2 m}

private def tests (x : Config 2 n) (a : ℕ) (i : Fin n) : Label := ball (x i) a

private theorem cap (hS : IsRawField S) (hQ : Q ∈ family S) (hs : Scales Q Δ)
    (hi : Function.Injective (Fin.append y x))
    (h₁ : ∀ i j, i ≠ j → t * t * powerKernel Δ (x i) (x j) < C)
    (h₂ : ∀ i j, i ≠ j → powerKernel Δ (y i) (y j) < C)
    (h₃ : ∀ i j, powerKernel Δ (x i) (y j) < C)
    (h₄ : ∀ i j, powerKernel Δ (y i) (x j) < C) :
    ∀ᶠ a in atTop, Cap Q (tests x a) (tests y a) C t := by
  obtain ⟨hy,hx,hd⟩ := Fin.append_injective_iff.mp hi
  have H₁ : ∀ᶠ a in atTop, ∀ i j, i ≠ j →
      t * t * (table Q [tests x a i] [tests x a j]).re ≤ C := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact .of_forall fun _ h => (h hij).elim
    exact (((pair_limit hS hQ hs (hx.ne hij)).const_mul (t*t)).eventually_le_const
      (h₁ i j hij)).mono fun _ h _ => h
  have H₂ : ∀ᶠ a in atTop, ∀ i j, i ≠ j →
      (table Q [tests y a i] [tests y a j]).re ≤ C := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact .of_forall fun _ h => (h hij).elim
    exact ((pair_limit hS hQ hs (hy.ne hij)).eventually_le_const
      (h₂ i j hij)).mono fun _ h _ => h
  have H₃ : ∀ᶠ a in atTop, ∀ i j, (table Q [tests x a i] [tests y a j]).re ≤ C :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (pair_limit hS hQ hs (hd j i).symm).eventually_le_const (h₃ i j)
  have H₄ : ∀ᶠ a in atTop, ∀ i j, (table Q [tests y a i] [tests x a j]).re ≤ C :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (pair_limit hS hQ hs (hd i j)).eventually_le_const (h₄ i j)
  filter_upwards [H₁,H₂,H₃,H₄] with a h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

def covariance (K : Kernel 2) (l : Fin n → Fin 2) (k : Fin m → Fin 2)
    (x : Config 2 n) (y : Config 2 m) : ℝ :=
  K (m+n) (Fin.append k l) (Fin.append y x) - K n l x * K m k y

private theorem mixed_limit (hS : IsRawField S) (hQ : Q ∈ family S) (hs : Scales Q Δ)
    (hi : Function.Injective (Fin.append y x)) (l : Fin n → Fin 2) (k : Fin m → Fin 2) :
    Tendsto (fun a => mixed Q (tests x a) (tests y a) l k) atTop
      (𝓝 (((Real.sqrt 2)^(m+n))⁻¹ * covariance (componentKernel Q) l k x y)) := by
  obtain ⟨hy,hx,_⟩ := Fin.append_injective_iff.mp hi
  have hu := (label_limit hS hQ hs (Fin.append k l) hi).sub
    ((label_limit hS hQ hs l hx).mul (label_limit hS hQ hs k hy))
  have he : ((Real.sqrt 2)^(m+n))⁻¹ * covariance (componentKernel Q) l k x y =
      ((Real.sqrt 2)^(m+n))⁻¹ * componentKernel Q _ (Fin.append k l) (Fin.append y x) -
      (((Real.sqrt 2)^n)⁻¹ * componentKernel Q _ l x) *
        (((Real.sqrt 2)^m)⁻¹ * componentKernel Q _ k y) := by
    rw [covariance,mul_sub,pow_add,mul_inv]
    ring
  rw [he]
  refine hu.congr fun a => ?_
  have ht : (fun i => (ball (Fin.append y x i) a).val) =
      Fin.append (fun i => (tests y a i).val) (fun i => (tests x a i).val) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [Fin.append_left,Fin.append_right,tests]
  rw [ht]
  rfl

theorem kernel_bound (hS : IsRawField S) (hQ : Q ∈ family S) (hs : Scales Q Δ)
    (hΔ : 0 < Δ) (l : Fin n → Fin 2) (k : Fin m → Fin 2)
    (hn : _root_.Even n) (hx : Function.Injective x) (hy : Function.Injective (Fin.cons 0 y)) :
    ∃ B : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0,
      |r^((n:ℝ)*Δ) * covariance (componentKernel Q) l k (r • x) y| ≤ B * r^(2 * Δ) := by
  obtain ⟨C,hC,hlim⟩ := scale hΔ hx hy
  obtain ⟨A,hA⟩ := mixed_bound (source hS hQ) l k hC.le hn
  let d := (Real.sqrt 2)^(m+n)
  refine ⟨d*A,?_⟩
  filter_upwards [hlim,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))]
    with r h hr hr'
  change 0 < r at hr
  obtain ⟨hi,h₁,h₂,h₃,h₄⟩ := h
  have hm := cap hS hQ hs hi h₁ h₂ h₃ h₄
  have ha := le_of_tendsto ((mixed_limit hS hQ hs hi l k).const_mul ((r^Δ)^n)).abs
    (hm.mono fun _ hw => hA _ _ _ (Real.rpow_pos_of_pos hr _) (Real.rpow_le_one hr.le hr'.le hΔ.le) hw)
  have hd : 0 < d := by unfold d; positivity
  refine Eq.trans_le ?_ ((mul_le_mul_of_nonneg_left ha hd.le).trans_eq ?_)
  · rw [← abs_of_pos hd,← abs_mul,mul_left_comm]
    rw [mul_inv_cancel_left₀ hd.ne',mul_comm (n:ℝ),Real.rpow_mul_natCast hr.le]
  rw [mul_assoc,two_mul,Real.rpow_add hr,sq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even
end
