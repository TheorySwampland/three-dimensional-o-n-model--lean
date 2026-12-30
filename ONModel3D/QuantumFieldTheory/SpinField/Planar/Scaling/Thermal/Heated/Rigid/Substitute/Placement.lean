module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Substitute.Fourier

/-! Transverse and longitudinal coordinates separate both marks
from the antipodal pulse and its mirror. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Substitute

open Critical Filter MeasureTheory NonGaussian
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed
open Dose
open Dose.Scalar (Test meter remove reference)
open Heated.Insertion (Base)
open scoped Topology

variable {ν μ : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {F : Observable} {r n j k : ℕ} {A C ε : ℝ}

open Stress.Fixed.Shell (mirror)
open Heated.Insertion (centered centered_continuous centered_depends)
open Truncate (Strong high high_pow high_nonneg)
open Detect (Row)

variable {G : Observable} {R s : ℕ} {β a B : ℝ}

open QFTInfra.Foundation
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open Heat (cosine)
open Heated.Exterior (gridWord)
open Heated.Insertion (mark far)
open Tangent (edgePair bondWord)

open Horizon (Scale image)
open QFTInfra.CFT
open Critical.Interaction hiding radius

variable {Q : FieldLaw 2} {m : Scale ν S hS p Q}
    {k H : ℕ → ℕ} {h t : ℝ}


def poles (t : ℝ) : Config 2 (1+1) := ![(t/2) • axis 0,-((t/2) • axis 0)]

def markSite (h : ℝ) : Config 2 2 := ![0,image h 0]

theorem pole_zero (t : ℝ) (i : Fin (1+1)) :
    poles t i 0 = t/2 ∨ poles t i 0 = -(t/2) := by
  fin_cases i <;> simp [poles,axis]

theorem pole_transverse (t : ℝ) (i : Fin (1+1)) : poles t i 2 = 0 := by
  fin_cases i <;> simp [poles,axis]

theorem marker_zero (h : ℝ) (j : Fin 2) : markSite h j 0 = 0 := by
  fin_cases j <;> simp [markSite,image]

theorem mark_injective (hh : 0 < h) : Function.Injective (markSite h) := by
  refine Matrix.injective_pair_iff_ne.mpr ?_
  intro he
  have := congrFun he 2
  simp [image,hh.ne'] at this

theorem separated (ht : 0 < t) (hh : 0 < h) :
    Function.Injective (Fin.append (poles t) (image h ∘ poles t)) := by
  have hp : Function.Injective (poles t) := by
    refine Matrix.injective_pair_iff_ne.mpr ?_
    intro he
    have h₀ := congrFun he 0
    simp [axis] at h₀
    linarith
  refine Fin.append_injective_iff.mpr ⟨hp,(Horizon.image_injective h).comp hp,?_⟩
  intro i j he
  have h₂ := congrFun he 2
  simp [image,pole_transverse,hh.ne'] at h₂

theorem pegs_limit (hk : Tendsto (fun i => (pitch (k i):ℝ)/m.u i) atTop (𝓝 t)) :
    Tendsto (fun i => m.atSite i ∘ pegs (k i)) atTop (𝓝 (poles t)) := by
  have ht := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp m.late)
  have hr := (hk.sub ht).div_const 2
  rw [sub_zero] at hr
  have he : Tendsto (fun i => (m.u i:ℝ)⁻¹ * (k i:ℝ)) atTop (𝓝 (t/2)) := by
    refine hr.congr fun i => ?_
    simp only [Function.comp_apply,pitch,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    ring
  refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun l => ?_
  fin_cases j <;> by_cases hl : l = 0 <;>
    simp [Scale.atSite,position,pegs,east,poles,axis,hl,reciprocal]
  · exact he
  exact he

theorem opposite_limit (hk : Tendsto (fun i => (pitch (k i):ℝ)/m.u i) atTop (𝓝 t))
    (hH : Tendsto (fun i => (H i:ℝ)/m.u i) atTop (𝓝 h)) :
    Tendsto (fun i => m.atSite i ∘ opposite (k i) (H i)) atTop (𝓝 (image h ∘ poles t)) := by
  refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun l => ?_
  have hx := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (pegs_limit hk) j) l
  simp only [Function.comp_def,opposite,m.position_image,image]
  by_cases hl : l = 2
  · simp only [ite_eq_left hl]
    exact (hH.const_mul 2).sub hx
  simp only [ite_eq_right hl]
  exact hx

theorem edges_limit (hH : Tendsto (fun i => (H i:ℝ)/m.u i) atTop (𝓝 h)) :
    Tendsto (fun i j => m.atSite i (edges (H i) j).1) atTop (𝓝 (markSite h)) := by
  refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun l => ?_
  fin_cases j
  · simp [edges,far,markSite,Scale.atSite,position]
  by_cases hl : l = 2
  · subst l
    have he := hH.const_mul 2
    simp [markSite,image]
    refine he.congr fun i => ?_
    simp [edges,far,Scale.atSite,position,reciprocal]
    ring
  simp [edges,far,markSite,Scale.atSite,position,image,hl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Substitute
end
