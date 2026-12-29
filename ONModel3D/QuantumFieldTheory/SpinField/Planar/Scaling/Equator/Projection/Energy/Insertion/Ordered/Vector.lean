module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.PointValue

/-! Products of the actual point insertions, with a complex time
gap and a real plane translation between successive letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion.Ordered

open Critical Critical.Rotation QFTInfra.Foundation
open Critical.Reconstruction.Chain (link link_real link_contraction points region points_spaced
  points_cons points_nil spaced_translate)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror)
open scoped InnerProductSpace

variable {M : MomentFamily 2} {K : Rotation.Kernel 2}
    {h : Reflected M (coordinateFieldMirror 0)}
    (V : PointFamily h K) (A : Fin 2 → h.gram.Space →L[ℂ] h.gram.Space) (t : ℝ)

def vector : (k : ℕ) → (Fin (k+1) → Fin 2) → (Fin k → ℂ) → (Fin k → Plane) → h.gram.Space
  | 0, l, _, _ => A (l 0) V.vacuum
  | k+1, l, z, y => A (l 0) (link h (z 0 - t) (y 0)
      (vector k (Fin.tail l) (Fin.tail z) (Fin.tail y)))

theorem estimate {R : ℝ} (hR : 0 ≤ R) (hn : ∀ j, ‖A j‖ ≤ R)
    (k : ℕ) (l : Fin (k+1) → Fin 2) (z : Fin k → ℂ) (y : Fin k → Plane)
    (hz : z ∈ region k t) : ‖vector V A t k l z y‖ ≤ R^(k+1) := by
  induction k with
  | zero =>
    rw [vector]
    refine ((A _).le_opNorm _).trans ?_
    rw [V.norm_vacuum,mul_one,pow_one]
    exact hn _
  | succ k ih =>
    have hx : 0 < (z 0 - (t : ℂ)).re := by simpa using sub_pos.mpr (hz 0)
    rw [vector,pow_succ']
    exact ((A _).le_opNorm _).trans (mul_le_mul (hn _)
      ((link_contraction h hx _ _).trans (ih _ _ _ (fun j => hz j.succ))) (norm_nonneg _) hR)

theorem holomorphic (k : ℕ) (l : Fin (k+1) → Fin 2) (y : Fin k → Plane) :
    DifferentiableOn ℂ (fun z => vector V A t k l z y) (region k t) := by
  induction k with
  | zero => exact differentiableOn_const _
  | succ k ih =>
    have hd : Differentiable ℂ (fun z : Fin (k+1) → ℂ => Fin.tail z) :=
      differentiable_pi.mpr fun j => differentiable_apply j.succ
    have hu := (ih (Fin.tail l) (Fin.tail y)).comp hd.differentiableOn
      (show Set.MapsTo _ (region (k+1) t) _ from fun _ hz j => hz j.succ)
    have hτ : DifferentiableOn ℂ (fun z : Fin (k+1) → ℂ =>
        h.complexTime (normal (axis_forward 0)) (z 0 - t)) (region (k+1) t) :=
      (h.differentiable_complexTime _).comp
        ((differentiable_apply 0).differentiableOn.sub_const (t : ℂ))
        (fun _ hz => by simpa using sub_pos.mpr (hz 0))
    exact (A (l 0)).differentiable.comp_differentiableOn
      (hτ.clm_apply ((orbit h 0 (y 0)).differentiable.comp_differentiableOn hu))

theorem on_real (ht : 0 < t)
    (ha : ∀ (j : Fin 2) (n : ℕ) (l : Fin n → Fin 2) (x : Config 2 n), Spaced 0 t x →
      A j (V.vector n l x) = V.vector (n+1) (Fin.cons j l) (prepend 0 t x))
    (k : ℕ) (l : Fin (k+1) → Fin 2) (τ : Fin k → ℝ) (y : Fin k → Plane)
    (hτ : ∀ j, t < τ j) :
    vector V A t k l (fun j => τ j) y = V.vector (k+1) l (points 0 t τ y) := by
  induction k with
  | zero =>
    have hl : Fin.cons (l 0) (Fin.elim0 : Fin 0 → Fin 2) = l := by
      funext j
      rw [show j = 0 by omega,Fin.cons_zero]
    rw [vector,points_nil,PointFamily.vacuum]
    erw [ha _ _ _ _ ⟨fun j => j.elim0,fun j => j.elim0⟩,hl]
  | succ k ih =>
    have htail (j : Fin k) : t < Fin.tail τ j := hτ j.succ
    have hp := points_spaced (i := 0) ht htail (Fin.tail y)
    have hd := sub_pos.mpr (hτ 0)
    rw [vector,points_cons]
    change A (l 0) (link h ((τ 0 : ℂ)-t) (y 0)
      (vector V A t k (Fin.tail l) (fun j => Fin.tail τ j) (Fin.tail y))) = _
    rw [← Complex.ofReal_sub,link_real h hd,ih _ _ _ htail]
    erw [V.translate _ (hp.positive ht) _ hd.le,ha _ _ _ _ (spaced_translate hp hd.le (y 0)),
      Fin.cons_self_tail]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion.Ordered
end
