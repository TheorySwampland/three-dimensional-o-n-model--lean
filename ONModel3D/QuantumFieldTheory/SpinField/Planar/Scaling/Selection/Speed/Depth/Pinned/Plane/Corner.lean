module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Cut.Cap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The corner combination of a cell, averaged over its two orientations in
time, is the slab reading of the cell up to a small error. The lateral
orientation costs a translate by one period. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open MeasureTheory Filter Finset StatisticalMechanics NonGaussian
open Stress.Fixed.Construction.Displacement (Invariant)
open Chain.Scale.Report.Gain.Carrier (logZ logZ_shift cuboid edge corner)
open PhaseDiagram (rotateConfig rotatePattern rotate_weight rotatePattern_measurePreserving)
open Stress.Fixed.Construction.Mesh.Rotation.Spectrum (along)
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {s : ℕ} {t : Fin 3} {C D : ℝ} {X Y : C(Ω,ℝ)}

theorem Small.comp_move (hν : IsFreeBoundaryState betaChi ν) (h : Small ν t s C X) (a : Site) : Small ν t s C (X.comp (Slab.move a)) :=
  Filter.Eventually.mono h fun n h => by rwa [centre_move hν,lateral_move,size_move hν]

theorem volume_invariant (t : Fin 3) (s : ℕ) (a b : ℤ) (u v : Bool) : Invariant (volume t s a b u v) := by
  intro O σ τ h
  have hτ : τ = rotateConfig O σ := funext fun x => Subtype.ext (h x)
  subst hτ
  refine congrArg Real.log ?_
  let B := room t s a b u v
  have hi := (rotatePattern_measurePreserving O B).integral_comp (rotatePattern O B).measurableEmbedding
    (weight betaChi B (O ∘ fun x => (σ x).val))
  refine hi.symm.trans ?_
  simp only [rotate_weight]
  rfl

private theorem invariant_move (h : Invariant X) (a : Site) : Invariant (X.comp (Slab.move a)) :=
  fun O _ _ he => h O _ _ fun _ => he _

private theorem reads_move {F : Finset Site} (h : DependsOn X (F : Set Site)) (a : Site) :
    DependsOn (X.comp (Slab.move a)) (move a F : Set Site) := fun _ _ he => h fun x hx =>
  he _ (mem_coe.mpr ((mem_move a x).mpr (mem_coe.mp hx)))

/-- Lateral moves by at most one period in each direction. -/
private theorem drift_small (hν : IsFreeBoundaryState betaChi ν) (hs : 1 ≤ s) {F : Finset Site} (hF : DependsOn X (F : Set Site))
    (hi : Invariant X) (w : Site) (c d : Bool) :
    Small ν t s 1 (X.comp (Slab.move (w + ((if c then Pi.single (t+1) (s:ℤ) else 0) + if d then Pi.single (t+2) (s:ℤ) else 0))) -
      X.comp (Slab.move w)) := by
  have step (Y : C(Ω,ℝ)) {G : Finset Site} (hG : DependsOn Y (G : Set Site)) (hY : Invariant Y) (c : Bool) {v : Site}
      (hv : v = Pi.single (t+1) (s:ℤ) ∨ v = Pi.single (t+2) (s:ℤ)) :
      Small ν t s (1/2) (Y.comp (Slab.move (if c then v else 0)) - Y) := by
    cases c
    · have h : Y.comp (Slab.move (if false then v else 0)) - Y = (0:ℝ) • Y := by
        ext σ
        have : Slab.move (0 : Site) σ = σ := funext fun x => congrArg σ (zero_add x)
        simp [this]
      rw [h]
      exact .of_forall fun n => by rw [centre_smul,lateral_smul,size_smul,abs_zero,zero_mul]; norm_num
    · exact translate_small hν hG hY hs (by norm_num) hv
  let v₁ : Site := if c then Pi.single (t+1) (s:ℤ) else 0
  let v₂ : Site := if d then Pi.single (t+2) (s:ℤ) else 0
  let Y := X.comp (Slab.move w)
  have h₁ := step Y (reads_move hF w) (invariant_move hi w) c (.inl rfl)
  have h₂ := step (Y.comp (Slab.move v₁)) (reads_move (reads_move hF w) v₁) (invariant_move (invariant_move hi w) v₁) d (.inr rfl)
  refine Eq.mp (congrArg₂ (Small ν t s) (by norm_num) ?_) (h₁.add h₂)
  have he : X.comp (Slab.move (w + (v₁+v₂))) = (Y.comp (Slab.move v₁)).comp (Slab.move v₂) := by
    ext σ
    refine congrArg X ?_
    funext x
    exact congrArg σ (show w + (v₁+v₂) + x = v₂ + (v₁ + (w+x)) by abel)
  rw [he]
  abel

private theorem prod_axis (t : Fin 3) (f : Fin 3 → ℝ) : ∏ j, f j = f t * f (t+1) * f (t+2) := by
  rw [Fin.prod_univ_three]
  fin_cases t <;> simp <;> ring

private def triple (t : Fin 3) : Bool × Bool × Bool ≃ (Fin 3 → Bool) where
  toFun p j := if j = t then p.1 else if j = t+1 then p.2.1 else p.2.2
  invFun h := (h t,h (t+1),h (t+2))
  left_inv p := by revert p t; decide
  right_inv h := by revert h t; decide

private theorem triple_values (t : Fin 3) (p q r : Bool) :
    triple t (p,q,r) t = p ∧ triple t (p,q,r) (t+1) = q ∧ triple t (p,q,r) (t+2) = r := by
  revert t p q r; decide

@[expose] noncomputable def cornerMap (s : ℕ) (e : Fin 3 → Bool) (l : Site) : C(Ω,ℝ) :=
  ⟨corner s e l,continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_logZ _)⟩

private def sgn (h : Bool) : ℝ := if h then -1 else 1

private theorem cuboid_logZ (e : Fin 3 → Bool) (l : Site) (h : Fin 3 → Bool) (σ : Ω) :
    logZ (cuboid (fun j => (edge s (e j) (h j) (l j)).1) fun j => (edge s (e j) (h j) (l j)).2) σ =
      volume t s (edge s (e t) (h t) (l t)).1 (edge s (e t) (h t) (l t)).2 (!h (t+1)) (!h (t+2))
        (Slab.move (site t 0 (if e (t+1) then l (t+1) else l (t+1)-s) (if e (t+2) then l (t+2) else l (t+2)-s) +
          ((if e (t+1) && h (t+1) then Pi.single (t+1) (s:ℤ) else 0) + if e (t+2) && h (t+2) then Pi.single (t+2) (s:ℤ) else 0)) σ) := by
  refine Eq.trans (congrArg (logZ · σ) ?_) (logZ_shift _ _ σ).symm
  ext x
  let w : Site := site t 0 (if e (t+1) then l (t+1) else l (t+1)-s) (if e (t+2) then l (t+2) else l (t+2)-s) +
    ((if e (t+1) && h (t+1) then Pi.single (t+1) (s:ℤ) else 0) + if e (t+2) && h (t+2) then Pi.single (t+2) (s:ℤ) else 0)
  have w₀ : w t = 0 := by
    simp only [w,Pi.add_apply,site_time]
    fin_cases t <;> split_ifs <;> simp
  have w₁ : w (t+1) = (if e (t+1) then l (t+1) else l (t+1)-s) + if e (t+1) && h (t+1) then (s:ℤ) else 0 := by
    simp only [w,Pi.add_apply,site_first]
    congr 1
    fin_cases t <;> split_ifs <;> simp
  have w₂ : w (t+2) = (if e (t+2) then l (t+2) else l (t+2)-s) + if e (t+2) && h (t+2) then (s:ℤ) else 0 := by
    simp only [w,Pi.add_apply,site_second]
    congr 1
    fin_cases t <;> split_ifs <;> simp
  rw [show x ∈ move w _ ↔ x-w ∈ _ by rw [← mem_move w (x-w),add_sub_cancel],mem_room,cuboid,Fintype.mem_piFinset,forall_axis t]
  simp only [mem_Ioo,Pi.sub_apply,w₀,w₁,w₂,sub_zero,extent]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · cases e (t+1) <;> cases h (t+1) <;> simp only [edge,Bool.false_eq_true,ite_true,ite_false,Bool.and_true,Bool.and_false,
      Bool.not_true,Bool.not_false] <;> omega
  · cases e (t+2) <;> cases h (t+2) <;> simp only [edge,Bool.false_eq_true,ite_true,ite_false,Bool.and_true,Bool.and_false,
      Bool.not_true,Bool.not_false] <;> omega

/-- The corner with its lateral orientation removed. -/
theorem corner_small (hν : IsFreeBoundaryState betaChi ν) (hs : 1 ≤ s) (t : Fin 3) (e : Fin 3 → Bool) (l : Site) :
    Small ν t s 8 (cornerMap s e l -
      (second (volume t s (edge s (e t) false (l t)).1 (edge s (e t) false (l t)).2) -
        second (volume t s (edge s (e t) true (l t)).1 (edge s (e t) true (l t)).2)).comp
        (Slab.move (site t 0 (if e (t+1) then l (t+1) else l (t+1)-s) (if e (t+2) then l (t+2) else l (t+2)-s)))) := by
  let w := site t 0 (if e (t+1) then l (t+1) else l (t+1)-s) (if e (t+2) then l (t+2) else l (t+2)-s)
  let V (p : Bool × Bool × Bool) := volume t s (edge s (e t) p.1 (l t)).1 (edge s (e t) p.1 (l t)).2 (!p.2.1) (!p.2.2)
  let v (p : Bool × Bool × Bool) : Site :=
    (if e (t+1) && p.2.1 then Pi.single (t+1) (s:ℤ) else 0) + if e (t+2) && p.2.2 then Pi.single (t+2) (s:ℤ) else 0
  let c (p : Bool × Bool × Bool) := sgn p.1 * sgn p.2.1 * sgn p.2.2
  have h₁ (p : Bool × Bool × Bool) : Small ν t s 1 (c p • ((V p).comp (Slab.move (w + v p)) - (V p).comp (Slab.move w))) := by
    have h := (drift_small (t := t) hν hs (logZ_reads (room t s (edge s (e t) p.1 (l t)).1 (edge s (e t) p.1 (l t)).2 (!p.2.1) (!p.2.2)))
      (volume_invariant t s _ _ _ _) w (e (t+1) && p.2.1) (e (t+2) && p.2.2)).smul (c p)
    refine h.mono (le_of_eq ?_)
    rcases p with ⟨p,q,r⟩
    cases p <;> cases q <;> cases r <;> norm_num [c,sgn]
  refine Eq.mp (congrArg₂ (Small ν t s) (by simp) ?_) (Small.sum univ fun p _ => h₁ p)
  have h₂ : cornerMap s e l = ∑ p, c p • (V p).comp (Slab.move (w + v p)) := by
    ext σ
    change corner s e l σ = _
    rw [corner,← (triple t).sum_comp,ContinuousMap.sum_apply]
    refine sum_congr rfl fun p _ => ?_
    obtain ⟨a₀,a₁,a₂⟩ := triple_values t p.1 p.2.1 p.2.2
    rw [cuboid_logZ (t := t),prod_axis t,a₀,a₁,a₂]
    rfl
  rw [h₂]
  simp only [smul_sub,sum_sub_distrib]
  refine congrArg _ ?_
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,V,c,sgn,second,ContinuousMap.sub_comp,ContinuousMap.add_comp,ite_true,
    Bool.false_eq_true,ite_false,Bool.not_true,Bool.not_false,w]
  module

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
