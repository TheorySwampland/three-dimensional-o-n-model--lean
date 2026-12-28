module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Pole

/-! Half-turns on the magnetic space, indexed by their fixed
axis. The three coordinate turns form the Klein four group. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg

open Critical
open Critical.Interaction hiding radius
open Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial hiding step
open Stress.Fusion.Odd
open Stress.Geometry
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t : ℝ} {x y : Magnetic K Δ} {i j k : Fin 3}

def pair (i : Fin 3) : Fin 3 × Fin 3 := ![(1,2),(0,2),(0,1)] i

theorem pair_lt (i : Fin 3) : (pair i).1 < (pair i).2 := by fin_cases i <;> decide

theorem pair_ne (i : Fin 3) : i ≠ (pair i).1 ∧ i ≠ (pair i).2 := by fin_cases i <;> decide

theorem pair_of_ne (h : i ≠ j) : i = (pair j).1 ∨ i = (pair j).2 := by
  revert h
  fin_cases i <;> fin_cases j <;> decide

theorem pair_exists (h : i < j) : ∃ k, pair k = (i,j) := by
  revert h
  fin_cases i <;> fin_cases j <;> decide

def half (i : Fin 3) := plane (pair i).1 (pair i).2 (-Real.pi)

theorem half_apply (i : Fin 3) (x : Point 2) (k : Fin 3) :
    half i x k = if k = i then x k else -x k := by
  fin_cases i <;> fin_cases k <;>
    norm_num [half,pair,plane,axis,Pi.single_apply] <;> ring

theorem half_twice (i : Fin 3) (x : Point 2) : half i (half i x) = x := by
  ext k
  simp only [half_apply]
  split <;> simp_all

theorem half_comp (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (x : Point 2) :
    half i (half j x) = half k x := by
  have hall : ∀ l : Fin 3, l = i ∨ l = j ∨ l = k := by
    revert hij hik hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  ext l
  rcases hall l with rfl | rfl | rfl <;>
    simp [half_apply,hij,hik,hjk,hij.symm,hik.symm,hjk.symm]

def flip (K : Kernel 2) (Δ : ℝ) (i : Fin 3) :=
  turn (magneticExtension K) Δ (pair i).1 (pair i).2 (-Real.pi)

variable (h : Geometry K Δ)
include h

theorem Geometry.flip_real (hx : x ∈ realSpan K Δ) (i : Fin 3) :
    flip K Δ i x ∈ realSpan K Δ := by
  refine real_map (flip K Δ i) ?_ _ hx
  intro a ha
  rw [vector_eq_state,flip,turn_state h.conformal (pair_lt i).ne _ _ a.good]
  exact real_state ha _

theorem Geometry.flip_inner (i : Fin 3) (x y : Magnetic K Δ) :
    ⟪flip K Δ i x,flip K Δ i y⟫_ℝ = ⟪x,y⟫_ℝ :=
  turn_inner h.conformal (pair_lt i).ne _ _ _

theorem Geometry.flip_flow (ht : UnitRadius t) (i : Fin 3) (x : Magnetic K Δ) :
    flip K Δ i (flow (magneticExtension K) Δ t x) =
      flow (magneticExtension K) Δ t (flip K Δ i x) :=
  turn_flow h.conformal h.bounded ht (pair_lt i).ne _ _

theorem Geometry.flip_twice (i : Fin 3) (x : Magnetic K Δ) :
    flip K Δ i (flip K Δ i x) = x := by
  have he : (flip K Δ i).comp (flip K Δ i) = ContinuousLinearMap.id ℝ (Magnetic K Δ) := by
    apply clm_ext_vector
    intro a
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,vector_eq_state,flip,
      turn_state h.conformal (pair_lt i).ne _ _ a.good,
      turn_state h.conformal (pair_lt i).ne _ _ (a.good.plane (pair_lt i).ne _)]
    exact congrArg (state _ _ _) (funext fun _ => half_twice i _)
  exact DFunLike.congr_fun he x

theorem Geometry.flip_comp (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (x : Magnetic K Δ) :
    flip K Δ i (flip K Δ j x) = flip K Δ k x := by
  have he : (flip K Δ i).comp (flip K Δ j) = flip K Δ k := by
    apply clm_ext_vector
    intro a
    simp only [ContinuousLinearMap.comp_apply,vector_eq_state,flip]
    rw [turn_state h.conformal (pair_lt j).ne _ _ a.good,
      turn_state h.conformal (pair_lt i).ne _ _ (a.good.plane (pair_lt j).ne _),
      turn_state h.conformal (pair_lt k).ne _ _ a.good]
    exact congrArg (state _ _ _) (funext fun _ => half_comp hij hik hjk _)
  exact DFunLike.congr_fun he x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg
end
