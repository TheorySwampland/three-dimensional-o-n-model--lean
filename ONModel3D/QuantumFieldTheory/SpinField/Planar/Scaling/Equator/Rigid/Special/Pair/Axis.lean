module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Reflect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Symmetry

/-! The exact lattice formula for the normal secant. The sign on
the translated second normal endpoint comes from spatial reflection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair

open Critical NonGaussian MeasureTheory Stress.Fixed Stress.Fixed.Construction
open Selection.Observation.Estimate.Discrete (Raw)
open Displacement.Odd (Parity)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : Raw} {r N : ℕ}

def profile (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Raw) : Profile :=
  fun i k a b c => cross ν U 2 i k (pos a b c)

private theorem coordinates (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Raw)
    (i k : Fin 3) (x : Site) :
    cross ν U 2 i k x = profile ν U i k (x 0) (x 1) (x 2) := by
  have he : pos (x 0) (x 1) (x 2) = x := by
    funext j
    fin_cases j <;> rfl
  rw [profile,he]

private theorem read_block (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Raw)
    (r N : ℕ) (i k : Fin 3) :
    sign k * sign 2 *
      (cross ν U 2 i k (stride (2*N) 2 + flip (stride r k) - stride r i) -
        cross ν U 2 i k (stride (2*N) 2 + flip (stride r k)) -
        cross ν U 2 i k (stride (2*N) 2 - stride r i) +
        cross ν U 2 i k (stride (2*N) 2)) =
      block (profile ν U) r (2*N) i k := by
  have hh (p q : Fin 3) :
      stride r p q = if p = q then (r:ℤ) else 0 := by
    simp [stride,Pi.single_apply,eq_comm]
  have hs : sign k * sign 2 = if k = 2 then 1 else -1 := by
    by_cases hk : k = 2 <;> simp [sign,hk]
  rw [hs]
  simp only [coordinates ν U,Pi.add_apply,Pi.sub_apply,flip,Parity.point,Parity.axial,
    hh,block,side,lateral,normal]
  simp [stride,sub_eq_add_neg]

theorem axis (hν : IsFreeBoundaryState betaChi ν) (hU : CubicTensor U)
    (hb : ∀ i j, IsBoundedObservable (fun σ => U σ i j))
    (hs : ∀ i j, DependsOn (fun σ => U σ i j) (box r : Set Site))
    (hr : r+r ≤ N) :
    Shell.mirror ν (jump U 2 r) N ^ 2 = stencil (profile ν U) r (2*N) := by
  rw [jump_sq hν hU hb hs hr,← reduce (profile ν U) _ _
    (fun i k a b c => cross_symm hν hU hb 2 i k (pos a b c))
    (cross_swap hν hU hb) (cross_flip hν hU hb)]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
    read_block ν U r N i k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair
end
