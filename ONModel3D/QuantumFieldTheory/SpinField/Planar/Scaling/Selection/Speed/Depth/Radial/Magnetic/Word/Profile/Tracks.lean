module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Algebra

/-! Compare real readings with a possibly complex target through a fixed
degree. Only the target constant term needs to be nonzero for inversion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile

open Finset Filter WordJet PowerSeries
open scoped Topology

variable {σ α : Type*} {l : Filter σ} {k : ℕ}
    {p q : σ → Direction} {P Q : PowerSeries ℂ}
    {s : Finset α} {f : α → σ → Direction} {F : α → PowerSeries ℂ}

def Tracks (l : Filter σ) (k : ℕ) (p : σ → Direction) (P : PowerSeries ℂ) : Prop :=
  ∀ j ≤ k, Tendsto (fun s => Complex.ofReal (coeff j (p s))) l (𝓝 (coeff j P))

namespace Tracks

theorem constant {u : σ → ℝ} {a : ℝ} (h : Tendsto u l (𝓝 a)) :
    Tracks l k (fun s => C (u s)) (C (a:ℂ)) := by
  intro j _
  by_cases hj : j = 0
  · simp only [hj,coeff_C,ite_true]
    exact (Complex.continuous_ofReal.tendsto _).comp h
  simp only [coeff_C,ite_eq_right hj,Complex.ofReal_zero]
  exact tendsto_const_nhds

theorem fixed (a : ℝ) : Tracks l k (fun _ => C a) (C (a:ℂ)) := constant tendsto_const_nhds

theorem zero : Tracks l k (fun _ => 0) 0 := by
  simpa only [map_zero,Complex.ofReal_zero] using (fixed (l := l) (k := k) 0)

theorem one : Tracks l k (fun _ => 1) 1 := by
  simpa only [map_one,Complex.ofReal_one] using (fixed (l := l) (k := k) 1)

theorem add (h : Tracks l k p P) (g : Tracks l k q Q) :
    Tracks l k (fun s => p s + q s) (P + Q) := by
  intro j hj
  simp only [map_add,Complex.ofReal_add]
  exact (h j hj).add (g j hj)

theorem mul (h : Tracks l k p P) (g : Tracks l k q Q) :
    Tracks l k (fun s => p s * q s) (P * Q) := by
  intro j hj
  simp only [coeff_mul,Complex.ofReal_sum,Complex.ofReal_mul]
  refine tendsto_finsetSum _ fun v hv => ?_
  have he := mem_antidiagonal.mp hv
  exact (h _ (by omega : v.1 ≤ k)).mul (g _ (by omega : v.2 ≤ k))

theorem sum (h : ∀ i ∈ s, Tracks l k (f i) (F i)) :
    Tracks l k (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, F i) := by
  intro j hj
  simp only [map_sum,Complex.ofReal_sum]
  exact tendsto_finsetSum _ fun i hi => h i hi j hj

theorem prod (h : ∀ i ∈ s, Tracks l k (f i) (F i)) :
    Tracks l k (fun t => ∏ i ∈ s, f i t) (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty] using (one (l := l) (k := k))
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem inv (h : Tracks l k p P) (hP : constantCoeff P ≠ 0) :
    Tracks l k (fun s => (p s)⁻¹) P⁻¹ := by
  have h₀ : Tendsto (fun s => Complex.ofReal (constantCoeff (p s))) l (𝓝 (constantCoeff P)) := by
    simpa only [coeff_zero_eq_constantCoeff_apply] using h 0 (Nat.zero_le _)
  intro j hj
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    simp_rw [coeff_inv j]
    by_cases hj' : j = 0
    · simp only [ite_eq_left hj',Complex.ofReal_inv]
      exact h₀.inv₀ hP
    simp only [ite_eq_right hj',Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_inv,Complex.ofReal_sum]
    refine (h₀.inv₀ hP).neg.mul (tendsto_finsetSum _ fun v hv => ?_)
    have he := mem_antidiagonal.mp hv
    by_cases hv' : v.2 < j
    · simp only [ite_eq_left hv',Complex.ofReal_mul]
      exact (h _ (by omega : v.1 ≤ k)).mul (ih v.2 hv' (hv'.le.trans hj))
    simp only [ite_eq_right hv',Complex.ofReal_zero]
    exact tendsto_const_nhds

end Tracks

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile
end
