module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Run
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.Radial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Convergence of eliminated tables when the law, the dimension, the finite
matrices, the centers and the radii converge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius

open QFTInfra.Foundation QFTInfra.CFT Filter
open Critical.Interaction (Kernel)
open Diagram (Shape Data Branch first last center size)
open scoped Topology

namespace Table

variable {I : Type*} {l : Filter I} {K : I → Kernel 2} {K₀ : Kernel 2} {Δ : I → ℝ} {Δ₀ : ℝ}
    {T : I → Table} {T₀ : Table} {U V : Set (Point 2)} {κ : Type} [Fintype κ]
    {k : I → Kit κ} {k₀ : Kit κ} {c : I → Point 2} {c₀ : Point 2} {R : I → ℝ} {R₀ r : ℝ}

/-- Similarities with convergent parameters. -/
theorem Converges.zoom (hT : Converges l T T₀ V) (hc : Tendsto c l (𝓝 c₀))
    (hR : Tendsto R l (𝓝 R₀)) (hΔ : Tendsto Δ l (𝓝 Δ₀)) (h₀ : 0 < R₀) :
    Converges l (fun a => Table.zoom (Δ a) (c a) (R a) (T a)) (Table.zoom Δ₀ c₀ R₀ T₀)
      ((fun x => c₀ + R₀ • x) '' V) :=
  hT.push (f := fun a x => c a + R a • x) (u := fun a _ => R a^Δ a)
    (fun _ _ _ hx => ⟨hc.add (hR.smul hx),hR.rpow hΔ (Or.inl h₀.ne')⟩)
    ((add_right_injective c₀).comp (smul_right_injective _ h₀.ne')).injOn

/-- The kits converge when their matrices do. The tables are fixed. -/
structure Kit.Converges (l : Filter I) (k : I → Kit κ) (k₀ : Kit κ) : Prop where
  entry : ∀ i j, Tendsto (fun a => (k a).entry i j) l (𝓝 (k₀.entry i j))
  inner : ∀ a, (k a).inner = k₀.inner
  outer : ∀ a, (k a).outer = k₀.outer
  inside : ∀ i, k₀.inner i ∈ Clean (Ball 0 unit)
  outside : ∀ i, k₀.outer i ∈ Clean (Inner 0 1)

theorem Converges.outer (hΔ : Tendsto Δ l (𝓝 Δ₀)) (hT : T₀ ∈ Clean (Inner 0 1)) :
    Converges l (fun a => Table.act (Δ a) (sphere 0 1 one_pos) T₀)
      (Table.act Δ₀ (sphere 0 1 one_pos) T₀)
      (Outer 0 1) := by
  have hne {x : Point 2} (hx : x ∈ Inner 0 1) : x ≠ (sphere 0 1 one_pos).pole := hx.1
  have h := (Converges.const (l := l) hT).push (f := fun _ => (sphere 0 1 one_pos).map)
    (f₀ := (sphere 0 1 one_pos).map) (u := fun a x => (sphere 0 1 one_pos).weight x^Δ a)
    (u₀ := fun x => (sphere 0 1 one_pos).weight x^Δ₀) (fun x₀ hx₀ x hx => ?_)
    fun x hx y hy he => Motion.injective (hne hx) (hne hy) he
  · refine h.mono ?_
    rintro _ ⟨x,hx,rfl⟩
    exact sphere_inner one_pos hx
  have hr : ContinuousAt (fun y : Point 2 => radius (y - 0)) x₀ :=
    (OrderedPhase.Flat.continuous_radius.comp (continuous_sub_right _)).continuousAt
  constructor
  · have hv : Continuous fun v : Point 2 => (0 : Point 2) + (1:ℝ)^2 • (1 : Stress.Tensor).mulVec v := by
      fun_prop
    have hi : ContinuousAt (fun y : Point 2 => inversion (y - 0)) x₀ :=
      ContinuousAt.comp (f := fun y : Point 2 => y - 0)
        (Stress.Insertion.Radial.inv_continuousAt (sub_ne_zero.mpr (hne hx₀)))
        (continuous_sub_right _).continuousAt
    have hc : ContinuousAt (sphere 0 1 one_pos).map x₀ :=
      ContinuousAt.comp (f := fun y : Point 2 => inversion (y - 0)) hv.continuousAt hi
    exact hc.tendsto.comp hx
  · have hc : ContinuousAt (sphere 0 1 one_pos).weight x₀ :=
      continuousAt_const.div (hr.pow 2) (pow_ne_zero 2 (Motion.offset (hne hx₀)).ne')
    exact (hc.tendsto.comp hx).rpow hΔ (Or.inl (Motion.weight_pos (hne hx₀)).ne')

/-- One elimination of a convergent family. -/
theorem Converges.cut (hT : Converges l T T₀ (Ball 0 unit)) (hΔ : Tendsto Δ l (𝓝 Δ₀))
    (hk : Kit.Converges l k k₀) (hK : Kernels l K K₀) (hs : ∀ a, Symmetric (K a))
    (hs₀ : Symmetric K₀) :
    Converges l (fun a => Table.cut (K a) (Δ a) (k a).entry (k a).inner (k a).outer (T a))
      (Table.cut K₀ Δ₀ k₀.entry k₀.inner k₀.outer T₀) (Ball 0 unit) := by
  have hd : Disjoint (Outer 0 1) (Ball 0 unit) := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have h₁ : 1 < radius (x - 0) := hx
    have h₂ : radius (x - 0) < unit := hy
    have h₃ : unit ≤ 1/1024 := le_rfl
    linarith only [h₁,h₂,h₃]
  have hcoef (i : κ) : Tendsto (fun a => coef (K a) (Δ a) (k a).entry (k a).outer i (T a)) l
      (𝓝 (coef K₀ Δ₀ k₀.entry k₀.outer i T₀)) := by
    refine tendsto_finsetSum _ fun j _ => (hk.entry i j).mul ?_
    have h := (((Converges.outer hΔ (hk.outside j)).mul hT hd).value hK hs hs₀)
    refine h.congr fun a => ?_
    rw [hk.outer a]
  have hsum := Converges.sum (l := l) (V := Ball 0 unit) Finset.univ
    (T := fun i a => (-coef (K a) (Δ a) (k a).entry (k a).outer i (T a)) • k₀.inner i)
    (T₀ := fun i => (-coef K₀ Δ₀ k₀.entry k₀.outer i T₀) • k₀.inner i)
    fun i _ => (Converges.const (hk.inside i)).smul (hcoef i).neg
  have h := hT.add hsum
  have hform (K : Kernel 2) (Δ : ℝ) (k : Kit κ) (X : Table) :
      X + ∑ i, (-coef K Δ k.entry k.outer i X) • k.inner i =
        Table.cut K Δ k.entry k.inner k.outer X := by
    rw [Table.cut,sub_eq_add_neg,← Finset.sum_neg_distrib]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => neg_smul _ _)
  rw [hform] at h
  have hfun : (fun a => Table.cut (K a) (Δ a) (k a).entry (k a).inner (k a).outer (T a)) =
      fun a => T a + ∑ i, (-coef (K a) (Δ a) (k a).entry (k a).outer i (T a)) • k₀.inner i :=
    funext fun a => by rw [← hform,hk.inner a]
  rw [hfun]
  exact h

/-- One mark with a convergent center and radius. -/
theorem Converges.mark (hT : Converges l T T₀ (Ball c₀ (R₀*unit))) (hΔ : Tendsto Δ l (𝓝 Δ₀))
    (hc : Tendsto c l (𝓝 c₀)) (hR : Tendsto R l (𝓝 R₀)) (h₀ : 0 < R₀)
    (hk : Kit.Converges l k k₀) (hK : Kernels l K K₀) (hs : ∀ a, Symmetric (K a))
    (hs₀ : Symmetric K₀) :
    Converges l (fun a => Table.mark (K a) (Δ a) (k a) (c a) (R a) (T a))
      (Table.mark K₀ Δ₀ k₀ c₀ R₀ T₀) (Ball c₀ (R₀*unit)) := by
  have hi : Tendsto (fun a => (R a)⁻¹) l (𝓝 R₀⁻¹) := hR.inv₀ h₀.ne'
  have hpos : 0 < R₀⁻¹ := inv_pos.mpr h₀
  have h₁ := (hT.zoom (hi.smul hc).neg hi hΔ hpos).mono (V := Ball 0 unit) (by
    rintro _ ⟨x,hx,rfl⟩
    have hx' : radius (x - c₀) < R₀*unit := hx
    change radius (-(R₀⁻¹ • c₀) + R₀⁻¹ • x - 0) < unit
    rw [sub_zero,neg_add_eq_sub,← smul_sub,Stress.Geometry.radius_smul hpos.le,
      inv_mul_lt_iff₀ h₀]
    exact hx')
  refine ((h₁.cut hΔ hk hK hs hs₀).zoom hc hR hΔ h₀).mono ?_
  rintro _ ⟨x,hx,rfl⟩
  have hx' : radius (x - 0) < unit := hx
  change radius (c₀ + R₀ • x - c₀) < R₀*unit
  rw [sub_zero] at hx'
  rw [add_sub_cancel_left,Stress.Geometry.radius_smul h₀.le]
  exact mul_lt_mul_of_pos_left hx' h₀

/-- A chain with convergent data. -/
theorem Converges.run {B : ℝ} (hB : 1 ≤ B) (hT : Converges l T T₀ (Ball c₀ (R₀*unit)))
    (hΔ : Tendsto Δ l (𝓝 Δ₀)) (hc : Tendsto c l (𝓝 c₀)) (hR : Tendsto R l (𝓝 R₀)) (h₀ : 0 < R₀)
    (hk : Kit.Converges l k k₀) (hK : Kernels l K K₀) (hs : ∀ a, Symmetric (K a))
    (hs₀ : Symmetric K₀) (n : ℕ) :
    Converges l (fun a => Table.run (K a) (Δ a) (k a) B (c a) (R a) (n+1) (T a))
      (Table.run K₀ Δ₀ k₀ B c₀ R₀ (n+1) T₀) (Ball c₀ (R₀*B^n*unit)) := by
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have key (n : ℕ) : Converges l (fun a => Table.run (K a) (Δ a) (k a) B (c a) (R a) n (T a))
      (Table.run K₀ Δ₀ k₀ B c₀ R₀ n T₀) (Ball c₀ (R₀*B^n*unit)) := by
    induction n with
    | zero => rwa [pow_zero,mul_one]
    | succ n ih =>
      refine (ih.mark hΔ hc (hR.mul_const (B^n)) (mul_pos h₀ (pow_pos hBpos n)) hk hK hs hs₀).mono
        (ball_mono ?_)
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ h₀.le) unit_pos.le
      exact pow_le_pow_right₀ hB (Nat.le_succ n)
  exact (key n).mark hΔ hc (hR.mul_const (B^n)) (mul_pos h₀ (pow_pos hBpos n)) hk hK hs hs₀

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius
end
