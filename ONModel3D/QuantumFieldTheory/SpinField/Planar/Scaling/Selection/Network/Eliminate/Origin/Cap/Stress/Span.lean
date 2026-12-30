module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Bend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Killing
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The charges of constant velocities determine all conformal charges.
Inversions around points away from the marks turn constant velocities into
special conformal ones, and these span all conformal Killing fields. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open Critical MeasureTheory Filter QFTInfra.CFT QFTInfra.Foundation Matrix
open Critical.Interaction (Kernel)
open Stress hiding reflection
open Stress.WardFlux
open Stress.WardFlux.Single
open Stress.Geometry (radius_pos radius_sq)
open scoped Topology ContDiff

variable {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {n : ℕ} {l : Fin n → Fin 2}
    {y : Config 2 n} {i : Fin n} {U V : Point 2 → Point 2} {g : Point 2 → ℝ}

/-- Constant velocities move one mark. -/
def Moved (G : ScalarStressKernel 2 (Fin 2)) (K : Kernel 2) : Prop :=
  ∀ {n : ℕ} (l : Fin n → Fin 2) {y : Config 2 n} {i : Fin n} {g : Point 2 → ℝ}, Function.Injective y →
    Captures g y i → ∀ a, localCharge G l y (fun _ => axis a) g = fderiv ℝ (K n l) y (Pi.single i (axis a))

/-- The law of one velocity at one mark. -/
structure Fits (G : ScalarStressKernel 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ) (l : Fin n → Fin 2)
    (y : Config 2 n) (i : Fin n) (V : Point 2 → Point 2) : Prop where
  smooth : ContDiff ℝ ∞ V
  killing : Killing V
  law : ∀ g, Captures g y i → localCharge G l y V g = localAction Δ (K n l) y V i

/-- A capturing function away from the origin. -/
theorem exists_captures (hy : Function.Injective y) (i : Fin n) (h₀ : y i ≠ 0) :
    ∃ g, Captures g y i ∧ (0 : Point 2) ∉ tsupport g := by
  have hU : IsOpen ({0}ᶜ ∩ {z : Point 2 | ∀ j, j ≠ i → z ≠ y j}) := by
    refine isOpen_compl_singleton.inter ?_
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ => isOpen_ne
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hU (y i) ⟨h₀,fun j hj h => hj (hy h).symm⟩
  let f : ContDiffBump (y i) := ⟨r/4,r/2,by positivity,by linarith⟩
  have ht : tsupport f ⊆ {0}ᶜ ∩ {z : Point 2 | ∀ j, j ≠ i → z ≠ y j} := by
    rw [f.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change r/2 < r; linarith)).trans hs
  refine ⟨f,⟨f.contDiff,f.hasCompactSupport,fun b => ?_⟩,fun h => (ht h).1 rfl⟩
  by_cases hb : b = i
  · subst hb
    filter_upwards [f.eventuallyEq_one] with z hz
    rw [hz,ite_eq_left rfl]
    rfl
  simp only [hb,ite_false]
  exact notMem_tsupport_iff_eventuallyEq.mp fun h => (ht h).2 b hb rfl

theorem captures_inverted (h : Captures g y i) (h₀ : ∀ j, y j ≠ 0) (hg : (0 : Point 2) ∉ tsupport g) :
    Captures (g ∘ inversion) (inversion ∘ y) i := by
  have hi {x : Point 2} (hx : x ≠ 0) : ContDiffAt ℝ ∞ inversion x := UniqueCFT.Kelvin.inv_smooth hx
  let L := (inversion : Point 2 → Point 2) '' tsupport g
  have hL : IsCompact L := h.compact.isCompact.image_of_continuousOn fun x hx =>
    (hi fun h => hg (h ▸ hx)).continuousAt.continuousWithinAt
  have hn {x : Point 2} (hx : x ∉ L) : (g ∘ inversion) x = 0 :=
    show g (inversion x) = 0 from
      image_eq_zero_of_notMem_tsupport fun h => hx ⟨inversion x,h,UniqueCFT.Kelvin.inv_inv x⟩
  have h0 : (0 : Point 2) ∉ L := by
    rintro ⟨x,hx,he⟩
    exact hg (UniqueCFT.Kelvin.inv_eq_zero.mp he ▸ hx)
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_,
    HasCompactSupport.of_support_subset_isCompact hL fun x hx => by_contra fun h => hx (hn h),fun b => ?_⟩
  · by_cases hx : x = 0
    · subst hx
      refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds h0] with z hz
      exact hn hz
    exact h.smooth.contDiffAt.comp x (hi hx)
  have hx : inversion (y b) ≠ 0 := fun h => h₀ b (UniqueCFT.Kelvin.inv_eq_zero.mp h)
  have hc := (hi hx).continuousAt.tendsto
  rw [show inversion (inversion (y b)) = y b from UniqueCFT.Kelvin.inv_inv (y b)] at hc
  exact hc.eventually (h.local_eq b)

namespace Fits

theorem add (hg : Fields G) (hy : Function.Injective y) (hU : Fits G K Δ l y i U)
    (hV : Fits G K Δ l y i V) : Fits G K Δ l y i (U + V) := by
  refine ⟨hU.smooth.add hV.smooth,hU.killing.add hV.killing hU.smooth hV.smooth,fun g hc => ?_⟩
  have h : localCharge G l y (U + V) g = localCharge G l y U g + localCharge G l y V g := by
    refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_))
      (integral_add (hg.local_integrable l hy hc hU.smooth) (hg.local_integrable l hy hc hV.smooth))
    simp only [WardFlux.Single.current,Pi.add_apply,mul_add,Finset.sum_add_distrib,add_mul]
  rw [h,hU.law g hc,hV.law g hc]
  simp only [localAction,Pi.add_apply,Pi.single_add,map_add,Killing.jac_add hU.smooth hV.smooth,
    Finset.sum_add_distrib]
  ring

theorem smul (hV : Fits G K Δ l y i V) (r : ℝ) : Fits G K Δ l y i (r • V) := by
  refine ⟨contDiff_const.smul hV.smooth,hV.killing.smul hV.smooth r,fun g hc => ?_⟩
  have h : localCharge G l y (r • V) g = r * localCharge G l y V g := by
    refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) (integral_const_mul r _)
    simp only [WardFlux.Single.current,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [h,hV.law g hc]
  simp only [localAction,Pi.smul_apply,Pi.single_smul,map_smul,Killing.jac_smul hV.smooth,smul_eq_mul,
    ← Finset.mul_sum]
  ring

theorem const (hg : Fields G) (h : Moved G K) (hy : Function.Injective y) (c : Point 2) :
    Fits G K Δ l y i (fun _ => c) := by
  have h₁ (a : Fin 3) : Fits G K Δ l y i (fun _ => axis a) := by
    refine ⟨contDiff_const,Killing.constant _,fun g hc => ?_⟩
    rw [h l hy hc a]
    simp [localAction,jac]
  have he : (fun _ => c) = c 0 • (fun _ : Point 2 => axis (0 : Fin 3)) +
      (c 1 • (fun _ : Point 2 => axis (1 : Fin 3)) + c 2 • (fun _ : Point 2 => axis (2 : Fin 3))) := by
    funext z d
    fin_cases d <;> simp [axis]
  rw [he]
  exact ((h₁ 0).smul _).add hg hy (((h₁ 1).smul _).add hg hy ((h₁ 2).smul _))

theorem centre (hg : Fields G) (hp : G.IsPrimary (fun _ => Δ)) (hK : Scalar K Δ) (h : Moved G K)
    (hy : Function.Injective y) (h₀ : ∀ j, y j ≠ 0) (a : Fin 3) : Fits G K Δ l y i (bent a) := by
  have hk : Killing (bent a) := by
    have h := (Killing.special a).smul (special_smooth a) (-1)
    rwa [show (-1:ℝ) • (fun z => specialField z a) = bent a from funext fun z => neg_one_smul ℝ _] at h
  refine ⟨bent_smooth a,hk,fun g hc => ?_⟩
  obtain ⟨f,hf,hf₀⟩ := exists_captures hy i (h₀ i)
  rw [hg.compare l hy (bent_smooth a) hk hc hf]
  have h₁ := charge_inversion hg hp l h₀ hf.smooth (fun z hz => hf.gradient hy z hz) a
  have hi : Function.Injective (inversion ∘ y) := UniqueCFT.Kelvin.inv_bijective.1.comp hy
  rw [h l hi (captures_inverted hf h₀ hf₀) a,
    action_inversion hK l hy h₀ i a] at h₁
  exact (mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr fun j _ =>
    (Real.rpow_pos_of_pos (radius_pos (h₀ j)) _).ne') h₁).symm

theorem shifted (hp : G.IsPrimary (fun _ => Δ)) (hK : Scalar K Δ) (hy : Function.Injective y) (b : Point 2)
    (h : Fits G K Δ l (fun j => y j + b) i V) : Fits G K Δ l y i (fun z => V (z + b)) := by
  have hs : ContDiff ℝ ∞ fun z : Point 2 => z + b := contDiff_id.add contDiff_const
  have hj (x : Point 2) (c d : Fin 3) : jac (fun z => V (z + b)) x c d = jac V (x + b) c d :=
    congrArg (fun L : Point 2 →L[ℝ] ℝ => L (axis d)) (fderiv_comp_add_right (f := fun z => V z c) (x := x) b)
  refine ⟨h.smooth.comp hs,fun x => ?_,fun g hc => ?_⟩
  · obtain ⟨d,hd⟩ := h.killing (x + b)
    exact ⟨d,fun a c => by rw [hj,hj]; exact hd a c⟩
  let f (z : Point 2) := g (z + -b)
  have hf : Captures f (fun j => y j + b) i := by
    refine ⟨hc.smooth.comp (contDiff_id.add contDiff_const),
      hc.compact.comp_homeomorph (Homeomorph.addRight (-b)),fun j => ?_⟩
    have ht : Tendsto (fun z : Point 2 => z + -b) (𝓝 (y j + b)) (𝓝 (y j)) :=
      (continuous_id.add continuous_const).tendsto' _ _ (add_neg_cancel_right (y j) b)
    exact ht.eventually (hc.local_eq j)
  have h₁ : localCharge G l y (fun z => V (z + b)) g = localCharge G l (fun j => y j + b) V f := by
    refine Eq.trans ?_ (integral_add_right_eq_self (μ := (volume : Measure (Point 2)))
      (fun x => ∑ a, WardFlux.Single.current G l (fun j => y j + b) V a x * fderiv ℝ f x (axis a)) b)
    refine integral_congr_ae (.of_forall fun x => ?_)
    have hd : fderiv ℝ f (x + b) = fderiv ℝ g x := by
      rw [show f = fun z => g (z + -b) from rfl,fderiv_comp_add_right,add_neg_cancel_right]
    dsimp only
    rw [hd]
    by_cases h₀ : fderiv ℝ g x = 0
    · simp only [h₀,zero_apply,mul_zero,Finset.sum_const_zero]
    have hinj := hc.gradient hy x (subset_tsupport _ h₀)
    refine Finset.sum_congr rfl fun a _ => congrArg (· * _) (Finset.sum_congr rfl fun c _ => congrArg (· * _) ?_)
    have h₂ := (hp _ (Fin.cons (.inr (Matrix.single a c 1)) (.inl ∘ l)) _ hinj).1 1 b 1 (by simp) one_pos
    have h₃ : (fun j => (1:ℝ) • (1 : Tensor).mulVec ((Fin.cons x y : Config 2 (n+1)) j) + b) =
        Fin.cons (x + b) (fun j => y j + b) := by
      simp only [one_mulVec,one_smul]
      exact Fin.comp_cons (fun z => z + b) x y
    have h₄ : ScalarStressKernel.transform (1 : Tensor) ∘
        (Fin.cons (.inr (Matrix.single a c 1)) (.inl ∘ l) : Fin (n+1) → Fin 2 ⊕ Tensor) =
        Fin.cons (.inr (Matrix.single a c 1)) (.inl ∘ l) := by
      funext j
      cases j using Fin.cases <;> simp [ScalarStressKernel.transform]
    rw [h₃,h₄,Real.one_rpow,one_mul] at h₂
    exact h₂.symm
  rw [h₁,h.law f hf,localAction,localAction]
  simp only [hj]
  have h₅ : K n l =ᶠ[𝓝 y] fun z => K n l (z + fun _ => b) := by
    filter_upwards [(Fixed.Construction.isOpen_injective_config n).eventually_mem hy] with z hz
    exact (hK.shift l hz b).symm
  rw [h₅.fderiv_eq,fderiv_comp_add_right,← hK.shift l hy b]
  rfl

end Fits

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
