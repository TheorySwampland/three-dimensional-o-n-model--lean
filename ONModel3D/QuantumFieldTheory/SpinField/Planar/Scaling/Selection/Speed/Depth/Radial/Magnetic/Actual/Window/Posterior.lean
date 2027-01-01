module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Chart.Posterior
import Mathlib.Tactic.Abel

/-! Evaluate a single posterior coefficient equation on a moving
layer. The next reading enters only through its mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window

open Filter Finset Module Reference Meet
open Meet.Detection Meet.Posterior Meet.Trajectory Meet.Resolvent
open FormalMultilinearSeries
open Layer.Word (profile)
open scoped Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Reading.Tests A E}
    {r : Row B X} {D D' : Detector A X} {u : E →L[ℝ] ℝ}
    {P : ℤ → FormalMultilinearSeries ℝ X (X × (E →L[ℝ] ℝ))}


private theorem mixed {k : ℕ} (r : Row B X) (u : E →L[ℝ] ℝ)
    (w : Fin k → Layers X (E →L[ℝ] ℝ)) (h : ∀ i, (w i).2.2 B.one = 0) :
    Kernel.mixed (r.posterior u) k w = 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    let e : Fin k ⊕ Fin 1 ≃ Fin (k+1) := finSumFinEquiv.trans (finCongr rfl)
    change r.posterior u k (fun j => (w (e (.inl j))).1.1) (w (e (.inr 0))).2.2 = 0
    rw [Row.posterior_apply,h,zero_smul]


theorem update_eq (r : Row B X) {v : E →L[ℝ] ℝ} (hu : u B.one = 1)
    (hv : v B.one = 1) (T : FormalMultilinearSeries ℝ X X) :
    update T (r.posterior u) v = update T (r.posterior u) u := by
  funext n
  match n with
  | 0 => rfl
  | 1 => rfl
  | n+2 =>
    apply ContinuousMultilinearMap.ext
    intro w
    apply Prod.ext
    · rfl
    change r.posterior u (n+2) (potential X (E →L[ℝ] ℝ) ∘ w) v + _ =
      r.posterior u (n+2) (potential X (E →L[ℝ] ℝ) ∘ w) u + _
    rw [Row.posterior_apply,Row.posterior_apply,hv,hu]

theorem resolve {T : FormalMultilinearSeries ℝ X X} {v : E →L[ℝ] ℝ}
    (hu : u B.one = 1) (hv : v B.one = 1) (i : ℤ) (hz : ∀ j, P j 0 = 0)
    (h : ∀ k w, right (r.posterior u) (P (i+1) k w) -
      left T (r.posterior u) v (P i k w) =
        (update T (r.posterior u) v).comp (Orbit.pair P i) k w) :
    (Kernel.product (r.posterior u) u).comp (Orbit.pair P i) =
      constFormalMultilinearSeries ℝ X u + Kernel.functional P i := by
  have hc : (FormalMultilinearSeries.id ℝ (Layers X (E →L[ℝ] ℝ)) 0).comp (Orbit.pair P i) =
      Orbit.pair P i := id_comp' _ _ 0 (by rw [Kernel.pair_zero hz]; rfl)
  have hb : baseline (r.posterior u) u = u := by rw [Row.baseline_apply,hu,one_smul]
  rw [Kernel.split T hb,Kernel.sum_comp,Kernel.sum_comp,Kernel.const_comp,
    Kernel.pair_map,Kernel.pair_map,hc]
  funext k
  apply ContinuousMultilinearMap.ext
  intro w
  have he := congrArg Prod.snd (h k w)
  let L := r.posterior u
  change -baseline L (P (i+1) k w).2 - (feedback L v (P i k w).1 - (P i k w).2) =
    ((update T (r.posterior u) v).comp (Orbit.pair P i) k w).2 at he
  rw [update_eq r hu hv] at he
  have hf : feedback L v = feedback L u := (r.feedback_eq u hv).trans (r.feedback_eq u hu).symm
  rw [hf] at he
  let c := constFormalMultilinearSeries ℝ X u k w
  change c + (feedback L u (P i k w).1 + baseline L (P (i+1) k w).2) +
    ((update T (r.posterior u) u).comp (Orbit.pair P i) k w).2 = c + (P i k w).2
  rw [← he]
  abel

theorem mixed_zero (i : ℤ) (h : ∀ k v, (P (i+1) k v).2 B.one = 0) :
    (Kernel.mixed (r.posterior u)).comp (Orbit.pair P i) = 0 := by
  funext k
  apply ContinuousMultilinearMap.ext
  intro v
  rw [FormalMultilinearSeries.comp,_root_.sum_apply]
  exact sum_eq_zero fun c _ => by
    rw [compAlongComposition_apply]
    exact mixed r u _ (fun _ => h _ _)

theorem posterior {T : FormalMultilinearSeries ℝ X X} {v : E →L[ℝ] ℝ}
    (hu : u B.one = 1) (hv : v B.one = 1) (i : ℤ) (hz : ∀ j, P j 0 = 0)
    (ht : ∀ k w, (P (i+1) k w).2 B.one = 0)
    (h : ∀ k w, right (r.posterior u) (P (i+1) k w) -
      left T (r.posterior u) v (P i k w) =
        (update T (r.posterior u) v).comp (Orbit.pair P i) k w) :
    Kernel.functional P i = r.terms.comp (Kernel.variation P i) := by
  have he := resolve hu hv i hz h
  rw [Kernel.product,Kernel.sum_comp,mixed_zero i ht,add_zero] at he
  have h₁ : (r.law u).comp (Kernel.variation P i) =
      constFormalMultilinearSeries ℝ X u + Kernel.functional P i := by
    rw [← he]
    symm
    funext k
    apply ContinuousMultilinearMap.ext
    intro v
    simp only [FormalMultilinearSeries.comp,_root_.sum_apply,compAlongComposition_apply]
    refine sum_congr rfl fun c _ => ?_
    change r.posterior u c.length (potential X (E →L[ℝ] ℝ) ∘
      (Orbit.pair P i).applyComposition c v) u = _
    rw [Row.posterior_apply,hu,one_smul]
    rfl
  rw [Row.law,Kernel.sum_comp,Kernel.const_comp] at h₁
  funext k
  apply ContinuousMultilinearMap.ext
  intro v
  have hb := DFunLike.congr_fun (congrFun h₁ k) v
  simp only [FormalMultilinearSeries.add_apply,_root_.add_apply] at hb
  exact (add_left_cancel hb).symm


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window
end
