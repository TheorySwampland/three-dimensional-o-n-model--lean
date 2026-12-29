module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Distant.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Entropy.Marginal
public import UniqueCFT.Entropy.SubmodularInfo
import Mathlib.Tactic.Ring

/-! Conditional mutual information pays for deleting the distant end
from a bounded prediction of the local pattern. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Distant

open Finset MeasureTheory UniqueCFT.Entropy Scaling.Equator.Loop.Time.Light.Wave
open Scaling.Equator.Prior.Square (shannon)
open scoped BigOperators Real

variable {α : Type} [DecidableEq α] {M Y Z D : Finset α}
variable (μ : ProbabilityMeasure (α → Bool))
variable (hMY : Disjoint M Y) (hMZ : Disjoint M Z) (hYZ : Disjoint Y Z)
variable (hD : M ∪ Y ∪ Z = D)

private def coordinates : Pattern D ≃ Pattern M × Pattern Y × Pattern Z :=
  (split (disjoint_union_right.mpr ⟨hMY,hMZ⟩) ((union_assoc _ _ _).symm.trans hD)).trans
    ((Equiv.refl _).prodCongr (split hYZ rfl))

private theorem entropy_eq_cmi (hM : M ⊆ D) (hY : Y ⊆ D) (hZ : Z ⊆ D) :
    Variance.entropy
      (fun x (w : Pattern Y × Pattern Z) =>
        weight μ ((coordinates hMY hMZ hYZ hD).symm (x,w)))
      (fun x w => Entropy.conditional μ x w.1 * Entropy.conditional μ x w.2) =
      cmi (shannon μ) Y M Z := by
  let e := coordinates hMY hMZ hYZ hD
  have hm (x : Pattern M) :
      Variance.mass (fun x (w : Pattern Y × Pattern Z) => weight μ (e.symm (x,w))) x =
        weight μ x := by
    let e' := split hYZ (rfl : Y ∪ Z = Y ∪ Z)
    have hu : M ∪ (Y ∪ Z) = D := (union_assoc _ _ _).symm.trans hD
    have hd := disjoint_union_right.mpr ⟨hMY,hMZ⟩
    change (∑ w : Pattern Y × Pattern Z, weight μ ((split hd hu).symm (x,e'.symm w))) = _
    calc
      _ = ∑ q : Pattern (Y ∪ Z), weight μ ((split hd hu).symm (x,q)) :=
        e'.symm.sum_comp _
      _ = _ := by simp only [weight_split, ← mul_sum, sum_weight, mul_one]
  change Variance.entropy (fun x (w : Pattern Y × Pattern Z) => weight μ (e.symm (x,w))) _ = _
  simp only [Variance.entropy, Variance.likelihood, hm]
  let a := Entropy.factor μ hY hM
  let b := Entropy.factor μ hZ hM
  have he : ∀ w : Pattern M × Pattern Y × Pattern Z, e (e.symm w) = w :=
    e.apply_symm_apply
  have h₁ (w : Pattern M × Pattern Y × Pattern Z) : restrictBits hM (e.symm w) = w.1 :=
    congrArg Prod.fst (he w)
  have h₂ (w : Pattern M × Pattern Y × Pattern Z) : restrictBits hY (e.symm w) = w.2.1 :=
    congrArg (fun u => u.2.1) (he w)
  have h₃ (w : Pattern M × Pattern Y × Pattern Z) : restrictBits hZ (e.symm w) = w.2.2 :=
    congrArg (fun u => u.2.2) (he w)
  calc
    _ = ∑ w : Pattern M × Pattern Y × Pattern Z, weight μ (e.symm w) *
        Real.log (weight μ (e.symm w) /
          (weight μ (restrictBits hM (e.symm w)) * (a (e.symm w) * b (e.symm w)))) := by
      simp only [a,b,Entropy.factor,h₁,h₂,h₃,Fintype.sum_prod_type]
    _ = ∑ p : Pattern D, weight μ p *
        Real.log (weight μ p / (weight μ (restrictBits hM p) * (a p * b p))) :=
      e.symm.sum_comp (fun p => weight μ p *
        Real.log (weight μ p / (weight μ (restrictBits hM p) * (a p * b p))))
    _ = ∑ p : Pattern D, (weight μ p * Real.log (weight μ p) -
        weight μ p * Real.log (weight μ (restrictBits hM p)) -
        weight μ p * Real.log (a p) - weight μ p * Real.log (b p)) := by
      refine sum_congr rfl fun p _ => ?_
      by_cases hz : weight μ p = 0
      · simp only [hz, zero_mul, sub_self]
      have hp : 0 < weight μ p := lt_of_le_of_ne (weight_nonneg μ p) (Ne.symm hz)
      have hmp := hp.trans_le (Entropy.weight_restrict_le μ hM p)
      have hap : 0 < a p := Entropy.factor_pos μ hY hM hp
      have hbp : 0 < b p := Entropy.factor_pos μ hZ hM hp
      rw [Real.log_div hz (mul_pos hmp (mul_pos hap hbp)).ne',
        Real.log_mul hmp.ne' (mul_pos hap hbp).ne', Real.log_mul hap.ne' hbp.ne']
      ring
    _ = _ := by
      simp only [sum_sub_distrib, Entropy.sum_log_restrict, a, b, Entropy.sum_log_factor,
        show (∑ p : Pattern D, weight μ p * Real.log (weight μ p)) = -shannon μ D by
          rw [shannon, neg_neg], cmi, union_comm M Z,
        show Y ∪ M ∪ Z = D by rw [union_comm Y M, hD]]
      ring

private theorem conditional_total (x : Pattern M) (L : Finset α) :
    (∑ y : Pattern L, Entropy.conditional μ x y) = 1 := by
  let F : Fintype (Pattern L) := by
    letI : DecidableEq α := Classical.decEq α
    infer_instance
  calc
    _ = ∑ y ∈ @univ (Pattern L) F, Entropy.conditional μ x y := by
      refine sum_congr ?_ fun _ _ => rfl
      ext y
      simp only [mem_univ]
    _ = 1 := Entropy.sum_conditional μ x L

include hMY hMZ hYZ hD

/-- A local reading with a distant predictor has a predictor using
only the common retained record. -/
theorem pattern (hM : M ⊆ D) (hY : Y ⊆ D) (hZ : Z ⊆ D)
    (f : Pattern (M ∪ Y) → ℝ) (g : Pattern (M ∪ Z) → ℝ)
    (hf : ∀ p, |f p| ≤ 1) (hg : ∀ p, |g p| ≤ 1) {δ : ℝ}
    (hδ : (∑ p : Pattern D, weight μ p *
      (f (restrictBits (union_subset hM hY) p) - g (restrictBits (union_subset hM hZ) p))^2) ≤ δ) :
    ∃ g₀ : Pattern M → ℝ, (∀ x, |g₀ x| ≤ 1) ∧
      (∑ p : Pattern D, weight μ p *
        (f (restrictBits (union_subset hM hY) p) - g₀ (restrictBits hM p))^2) ≤
          δ + 16*√(cmi (shannon μ) Y M Z) := by
  let e := coordinates hMY hMZ hYZ hD
  let eY := split hMY (rfl : M ∪ Y = M ∪ Y)
  let eZ := split hMZ (rfl : M ∪ Z = M ∪ Z)
  let p (x : Pattern M) (y : Pattern Y) (z : Pattern Z) := weight μ (e.symm (x,y,z))
  let f' (x : Pattern M) (y : Pattern Y) := f (eY.symm (x,y))
  let g' (x : Pattern M) (z : Pattern Z) := g (eZ.symm (x,z))
  have hr (u : Pattern D) : (e u).1 = restrictBits hM u := rfl
  have hY' (u : Pattern D) : (e u).2.1 = restrictBits hY u := rfl
  have hZ' (u : Pattern D) : (e u).2.2 = restrictBits hZ u := rfl
  have hl (u : Pattern D) : f' (e u).1 (e u).2.1 = f (restrictBits (union_subset hM hY) u) :=
    congrArg f (eY.symm_apply_apply (restrictBits (union_subset hM hY) u))
  have hg' (u : Pattern D) : g' (e u).1 (e u).2.2 = g (restrictBits (union_subset hM hZ) u) :=
    congrArg g (eZ.symm_apply_apply (restrictBits (union_subset hM hZ) u))
  have hm : (∑ x, ∑ y, ∑ z, p x y z) = 1 := by
    simpa only [Fintype.sum_prod_type, p] using
      (e.symm.sum_comp (weight μ)).trans (sum_weight μ D)
  have hac (x : Pattern M) (y : Pattern Y) (z : Pattern Z) (hp : 0 < p x y z) :
      0 < Entropy.conditional μ x y * Entropy.conditional μ x z := by
    have he := e.apply_symm_apply (x,y,z)
    have hm' : restrictBits hM (e.symm (x,y,z)) = x := (hr (e.symm (x,y,z))).symm.trans (congrArg Prod.fst he)
    have hy' : restrictBits hY (e.symm (x,y,z)) = y := (hY' (e.symm (x,y,z))).symm.trans (congrArg (fun v => v.2.1) he)
    have hz' : restrictBits hZ (e.symm (x,y,z)) = z := (hZ' (e.symm (x,y,z))).symm.trans (congrArg (fun v => v.2.2) he)
    have h := mul_pos (Entropy.factor_pos μ hY hM hp) (Entropy.factor_pos μ hZ hM hp)
    simpa only [Entropy.factor, hm', hy', hz'] using h
  have hreindex (q : Pattern M → Pattern Y → Pattern Z → ℝ) :
      (∑ x, ∑ y, ∑ z, p x y z * q x y z) =
        ∑ u : Pattern D, weight μ u * q (e u).1 (e u).2.1 (e u).2.2 := by
    simpa only [p, Fintype.sum_prod_type, Equiv.apply_symm_apply] using
      e.symm.sum_comp (fun u => weight μ u * q (e u).1 (e u).2.1 (e u).2.2)
  have hδ' : loss p f' g' ≤ δ := by
    rw [loss, hreindex (fun x y z => (f' x y-g' x z)^2)]
    simpa only [hl, hg'] using hδ
  obtain ⟨g₀, h₀, hout⟩ := exists_predictor
    (fun x y z => weight_nonneg μ (e.symm (x,y,z))) hm
    (Entropy.conditional_nonneg μ) (Entropy.conditional_nonneg μ)
    (fun x => conditional_total μ x Y) (fun x => conditional_total μ x Z)
    hac (fun x y => hf (eY.symm (x,y))) (fun x z => hg (eZ.symm (x,z)))
    (entropy_eq_cmi μ hMY hMZ hYZ hD hM hY hZ).le hδ'
  rw [loss, hreindex (fun x y _ => (f' x y-g₀ x)^2)] at hout
  simp only [hl] at hout
  exact ⟨g₀,h₀,by simpa only [hr] using hout⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Distant
end
