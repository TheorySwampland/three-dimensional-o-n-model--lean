module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Block.Definition

/-!
# Representing a color-preserving block projection by admissible magnetic windows
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)
open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

namespace White

open Filter Matrix
open Gaussian (Table Frame)

open Block (Partition)

variable {m : ℕ} {T H : ℝ}

theorem scale_bound (hν : IsFreeBoundaryState betaChi ν)
    (hr : 0 < r) (hT : 0 < T) (hH : 0 < H) {u : ℝ} (hu : u^2 * (r:ℝ)^3 ≤ H) :
    |u * amplitude ν T r| ≤ T * Real.sqrt (27*H) / Fold.scale ν (3*r) := by
  have hx := Threshold.boxSum_pos hν (2*(3*r))
  apply le_of_sq_le_sq _ (by unfold Fold.scale; positivity)
  rw [sq_abs,mul_pow,amplitude,div_pow,Real.sq_sqrt hx.le,div_pow,mul_pow,
    Real.sq_sqrt (by positivity),Fold.scale,Real.sq_sqrt (by positivity)]
  push_cast
  field_simp
  nlinarith only [hu]

variable (P : Partition (Index r) (Fin m)) (c : Fin m → Fin 2)

def coeff (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℝ) (j : Fin m) (x : Site) :=
  if h : x ∈ band r then P.matrix (⟨x,h⟩, c j) j * amplitude ν T r else 0

theorem coeff_support (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℝ) (j : Fin m)
    (x : Site) (hx : x ∉ band r) : coeff P c ν T j x = 0 :=
  dite_eq_right hx

theorem coeff_read (hc : ∀ i, c (P.tag i) = i.2)
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℝ)
    (σ : SpinConfiguration 2) (j : Fin m) :
    Signal.field (box (3*r)) (coeff P c ν T j) (c j) σ =
      (P.matrixᵀ *ᵥ signal ν T r σ) j := by
  let f (x : Site) := coeff P c ν T j x * (σ x).val (c j)
  have hs : ∑ x ∈ band r, f x = ∑ x ∈ box (3*r), f x := by
    refine Finset.sum_subset Finset.sdiff_subset (fun x _ hx => ?_)
    unfold f
    rw [coeff_support P c ν T j x hx, zero_mul]
  change (∑ x ∈ box (3*r), f x) = _
  rw [← hs,mulVec,dotProduct,Fintype.sum_prod_type]
  refine Finset.sum_bij (fun x hx => (⟨x,hx⟩ : ↥(band r))) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => congrArg Subtype.val h) (fun y _ => ⟨y.val,y.property,rfl⟩) ?_
  intro x hx
  rw [Finset.sum_eq_single (c j)]
  · simp only [f,coeff,dite_eq_left hx,transpose_apply,signal,mul_assoc]
  · intro i _ hi
    have hn : P.tag (⟨x,hx⟩,i) ≠ j := by
      intro he
      have h := hc (⟨x,hx⟩,i)
      rw [he] at h
      exact hi h.symm
    rw [transpose_apply]
    simp only [Partition.matrix,Matrix.of_apply,ite_eq_right hn,zero_mul]
  · intro hn
    exact False.elim (hn (Finset.mem_univ _))

theorem encode (hν : IsFreeBoundaryState betaChi ν)
    (hr : 0 < r) (hT : 0 < T) (hH : 0 < H)
    (hc : ∀ i, c (P.tag i) = i.2)
    (hm : ∀ i j, P.matrix i j ^ 2 * (r:ℝ)^3 ≤ H) :
    ∃ W : Window ν (T * Real.sqrt (27*H)) m r, Reads P.frame W T := by
  have hb (j : Fin m) (x : Site) :
      |coeff P c ν T j x| ≤ T * Real.sqrt (27*H) / Fold.scale ν (3*r) := by
    unfold coeff
    split
    · exact scale_bound hν hr hT hH (hm _ _)
    · rw [abs_zero]
      unfold Fold.scale
      positivity
  exact ⟨⟨c,coeff P c ν T,coeff_support P c ν T,hb⟩,
    fun σ => funext (coeff_read P c hc ν T σ)⟩

end White

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report
end
