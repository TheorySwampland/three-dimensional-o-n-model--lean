module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Leibniz.Definition
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! A directional jet is an ordinary derivative on an affine line.
Splitting off the first coordinate then gives the binomial Leibniz formula. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion

open Critical QFTInfra.Foundation MeasureTheory
open UniqueCFT.Diamond (time)
open scoped ContDiff

private theorem direction_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : V) {F : ℕ → V → ℝ} (hF : ContDiff ℝ ∞ (F 0))
    (hstep : ∀ k, F (k+1) = fun x => fderiv ℝ (F k) x v) (k : ℕ) :
    ContDiff ℝ ∞ (F k) := by
  induction k with
  | zero => exact hF
  | succ k ih =>
    rw [hstep]
    exact (ih.fderiv_right (by simp : ∞ + 1 ≤ ∞)).clm_apply contDiff_const

private theorem direction_line {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x v : V) {F : ℕ → V → ℝ} (hF : ContDiff ℝ ∞ (F 0))
    (hstep : ∀ k, F (k+1) = fun x => fderiv ℝ (F k) x v) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ => F 0 (x + t • v)) = fun t => F k (x + t • v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, hstep]
    funext t
    have ha : HasDerivAt (fun t : ℝ => x + t • v) v t := by
      simpa only [one_smul] using (((hasDerivAt_id' t).smul_const v).const_add x)
    have hd := ((direction_smooth v hF hstep k).differentiable (by simp) (x + t • v)).hasFDerivAt
    exact (hd.comp_hasDerivAt t ha).deriv

theorem jet_line {n : ℕ} (x y : Config 2 n) {g : Config 2 n → ℝ}
    (hg : ContDiff ℝ ∞ g) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ => g (x + t • y)) = fun t => jet y k g (x + t • y) :=
  direction_line x y (F := fun k => jet y k g) hg (fun _ => rfl) k

theorem jet_smooth {n : ℕ} (y : Config 2 n) {g : Config 2 n → ℝ}
    (hg : ContDiff ℝ ∞ g) (k : ℕ) : ContDiff ℝ ∞ (jet y k g) :=
  direction_smooth y (F := fun k => jet y k g) hg (fun _ => rfl) k

theorem timeJet_smooth {f : Point 2 → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (Gevrey.timeJet k f) :=
  direction_smooth time (F := fun k => Gevrey.timeJet k f) hf (fun _ => rfl) k

private theorem timeJet_line (f : RealTest) (x : Point 2) (w : ℝ) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ => f (x + t • (w • time))) 0 = w^k * Gevrey.timeJet k f x := by
  let g (t : ℝ) := f (x + t • time)
  have hg : ContDiff ℝ ∞ g := (f.smooth ⊤).comp (by fun_prop)
  have h : (fun t : ℝ => f (x + t • (w • time))) = fun t => g (w*t) := by
    funext t
    simp only [g, smul_smul, mul_comm t]
  rw [h, iteratedDeriv_comp_const_mul (hg.of_le (by simp))]
  have he := congrFun (direction_line x time (F := fun k => Gevrey.timeJet k f)
    (f.smooth ⊤) (fun _ => rfl) k) 0
  simpa only [g, Gevrey.timeJet, mul_zero, zero_smul, add_zero] using congrArg (w^k * ·) he

theorem jet_product_succ {n : ℕ} (f : Fin (n+1) → RealTest) (w : Fin (n+1) → ℝ)
    (x : Config 2 (n+1)) (k : ℕ) :
    jet (fun i => w i • time) k (fun z => ∏ i, f i (z i)) x =
      ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) *
        (w 0 ^ j * Gevrey.timeJet j (f 0) (x 0)) *
        jet (fun i : Fin n => w i.succ • time) (k-j) (fun z => ∏ i, f i.succ (z i))
          (fun i => x i.succ) := by
  let G (z : Config 2 (n+1)) := ∏ i, f i (z i)
  let T (z : Config 2 n) := ∏ i, f i.succ (z i)
  let u : Config 2 n := fun i => x i.succ
  let v : Config 2 n := fun i => w i.succ • time
  let F (t : ℝ) := f 0 (x 0 + t • (w 0 • time))
  let H (t : ℝ) := T (u + t • v)
  have hG : ContDiff ℝ ∞ G :=
    contDiff_prod fun i _ => (f i).smooth ⊤ |>.comp (contDiff_apply ℝ _ i)
  have hT : ContDiff ℝ ∞ T :=
    contDiff_prod fun i _ => (f i.succ).smooth ⊤ |>.comp (contDiff_apply ℝ _ i)
  have hF : ContDiff ℝ ∞ F := (f 0).smooth ⊤ |>.comp (by fun_prop)
  have hH : ContDiff ℝ ∞ H :=
    hT.comp (show ContDiff ℝ ∞ (fun t : ℝ => u + t • v) by fun_prop)
  have he : (fun t : ℝ => G (x + t • (fun i => w i • time))) = fun t => F t * H t := by
    funext t
    simp only [G, T, F, H, u, v, Fin.prod_univ_succ, Pi.add_apply, Pi.smul_apply]
  have h := congrFun (jet_line x (fun i => w i • time) hG k) 0
  rw [he, iteratedDeriv_fun_mul (hF.of_le (by simp)).contDiffAt (hH.of_le (by simp)).contDiffAt] at h
  simp only [zero_smul, add_zero] at h
  change jet (fun i => w i • time) k G x = _
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  have ht := congrFun (jet_line u v hT (k-j)) 0
  simp only [zero_smul, add_zero] at ht
  rw [show iteratedDeriv j F 0 = _ from timeJet_line _ _ _ _,
    show iteratedDeriv (k-j) H 0 = _ from ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion
end
