module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Pair
import Mathlib.Tactic.Ring

/-! The directional derivative of the spatial moment with a fixed
pair of radial gates. All volume and mesh factors remain in place. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open scoped Topology

open Critical NonGaussian Stress.Fixed
open Equator.Quiet.Profile.Insertion (cut)

def coefficient (F : Frame) (a L : ℝ) (i : Fin 3) (z : Site) :=
  ((exp F.t)^3)⁻¹ * cut L (F.position z) * (1-cut a (F.position z)) * F.position z i

def momentDensity (F : Frame) (u v a L : ℝ) (f ω : Point 2 → ℝ) (i : Fin 3) (x : Point 2) :=
  ∑ z ∈ box (F.extent L), coefficient F a L i z * pairDensity F u v z f ω x

variable {F : Frame} {W ω b : Point 2 → ℝ}

theorem moment_derivative
    (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    (hW : Continuous W) (hK : HasCompactSupport W) (ho : Continuous ω) (hb : Continuous b)
    (u v a L : ℝ) (i : Fin 3) :
    HasDerivAt (fun r : ℝ => F.moment u v a L (F.source W (ω + r • b)) (ω + r • b) i)
      (∑ z ∈ box (F.extent L), coefficient F a L i z * F.response u v z W ω b) 0 := by
  unfold Frame.moment
  refine HasDerivAt.fun_sum fun z _ => ?_
  rw [response_eq hν hρ hA hW hK ho hb]
  exact (pair_derivative hν hρ hA hW hK ho hb u v z).const_mul (coefficient F a L i z)

theorem moment_distribution
    (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    (hW : Continuous W) (hK : HasCompactSupport W) (ho : Continuous ω) (hb : Continuous b)
    (u v a L : ℝ) (i : Fin 3) :
    let f := F.source W ω
    Integrable (fun x => b x * momentDensity F u v a L f ω i x) ∧
    HasDerivAt (fun r : ℝ => F.moment u v a L (F.source W (ω + r • b)) (ω + r • b) i)
      ((∫ x, b x * momentDensity F u v a L f ω i x) +
        ∑ z ∈ box (F.extent L), coefficient F a L i z *
          (b 0 * firstMass F u v z f ω + b (F.position z) * secondMass F u v z f ω)) 0 := by
  intro f
  let g (z : Site) (x : Point 2) := coefficient F a L i z * (b x * pairDensity F u v z f ω x)
  have hi (z : Site) (_ : z ∈ box (F.extent L)) : Integrable (g z) :=
    (pair_distribution hν hρ hA hW hK ho hb u v z).1.const_mul _
  have he : (fun x => b x * momentDensity F u v a L f ω i x) =
      fun x => ∑ z ∈ box (F.extent L), g z x := by
    funext x
    unfold momentDensity
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => mul_left_comm _ _ _
  rw [he]
  refine ⟨integrable_finsetSum _ hi, (moment_derivative hν hρ hA hW hK ho hb u v a L i).congr_deriv ?_⟩
  rw [integral_finsetSum _ hi, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold g
  rw [(pair_distribution hν hρ hA hW hK ho hb u v z).2, integral_const_mul]
  dsimp only [f]
  ring


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion
end
