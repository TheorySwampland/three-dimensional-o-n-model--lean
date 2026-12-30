module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Isotropic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial.Direction
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Ring

/-! The divergence of an isotropic tensor of orbits as a one-form in the
coordinates of the physical network. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Filter QFTInfra.Foundation
open Stress (Tensor)
open Radial (Plane upper Orbit Shifts along contraction Spherical)
open Local (cool)
open Probe (Clock)
open scoped Topology Matrix InnerProductSpace ContDiff

/-- Physical coordinates of a point of space. -/
@[expose] def unpoint (x : Point 2) : ℝ × Plane := (x 0,!₂[x 2,x 1])

theorem point_unpoint (x : Point 2) : point (unpoint x) = x := by
  funext i
  fin_cases i <;> rfl

theorem unpoint_smooth : ContDiff ℝ ∞ unpoint := by
  refine ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).contDiff).prodMk (contDiff_euclidean.mpr fun i => ?_)
  fin_cases i
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).contDiff
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).contDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : Point 2 → Fin 3 → Fin 3 → E}

/-- The divergence of a tensor as a one-form. -/
@[expose] def oneForm (T : Point 2 → Fin 3 → Fin 3 → E) (j : Fin 3) (q : ℝ × Plane) : E :=
  divergence T (point q) (Pi.single (Equiv.swap 1 2 j) 1)

theorem divergence_linear {x : Point 2} (hT : ∀ i j, DifferentiableAt ℝ (fun x => T x i j) x)
    (v : Point 2) : divergence T x v = v 0 • divergence T x (Pi.single 0 1) +
      v 1 • divergence T x (Pi.single 1 1) + v 2 • divergence T x (Pi.single 2 1) := by
  have h (l : Fin 3) : divergence T x (Pi.single l 1) =
      ∑ a, fderiv ℝ (fun x => T x a l) x (Pi.single a 1) := by
    rw [divergence_eq hT]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single l (fun j _ hj => by rw [Pi.single_eq_of_ne hj,zero_smul]) (by simp),
      Pi.single_eq_same,one_smul]
  rw [divergence_eq hT,h,h,h,Finset.smul_sum,Finset.smul_sum,Finset.smul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => Fin.sum_univ_three _

theorem along_oneForm {q : ℝ × Plane} (hT : ∀ i j, DifferentiableAt ℝ (fun x => T x i j) (point q))
    (a : ℝ) (y : Plane) : along (oneForm T) a y q = divergence T (point q) (point (a,y)) := by
  rw [divergence_linear hT]
  have h₁ : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have h₂ : Equiv.swap (1 : Fin 3) 2 (Fin.succ 0) = 2 := by decide
  have h₃ : Equiv.swap (1 : Fin 3) 2 (Fin.succ 1) = 1 := by decide
  rw [along,Fin.sum_univ_two,oneForm,oneForm,oneForm,h₁,h₂,h₃,add_assoc,
    add_comm (y 0 • _)]
  rfl

private theorem length (a : ℝ) (y : Plane) : ∑ i, point (a,y) i^2 = a^2 + ‖y‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  refine (Fin.sum_univ_three _).trans ?_
  change a^2 + y 1^2 + y 0^2 = _
  simp only [Real.norm_eq_abs,sq_abs]
  ring

theorem oneForm_spherical (hT : Isotropic T)
    (hd : ∀ x : Point 2, 0 < x 0 → ∀ i j, DifferentiableAt ℝ (fun x => T x i j) x) :
    Spherical (oneForm T) := by
  intro a b y z ha hb h
  obtain ⟨O,hO,hξ⟩ := exists_turn (ξ := point (a,y)) (ξ' := point (b,z)) (by rw [length,length,h])
  have pos {a : ℝ} (ha : 0 < a) (y : Plane) : 0 < point (a/2,y) 0 := half_pos ha
  have sep (a : ℝ) (y : Plane) : point (a/2,y) - timeFlip *ᵥ point (a/2,0) = point (a,y) := by
    rw [timeFlip_point]
    funext i
    rw [Pi.sub_apply,Collision.Mirror.point_apply]
    fin_cases i <;> simp [point]
  have flip (a : ℝ) (y : Plane) : timeFlip *ᵥ point (a,-y) = -point (a,y) := by
    rw [timeFlip_point]
    funext i
    rw [Pi.neg_apply,Collision.Mirror.point_apply]
    fin_cases i <;> simp [point]
  rw [contraction,contraction,along_oneForm (hd _ (pos ha 0)),along_oneForm (hd _ (pos ha y)),
    along_oneForm (hd _ (pos hb 0)),along_oneForm (hd _ (pos hb z)),← hξ]
  refine (divergence_pair hT hd hO (pos ha 0) (pos ha y) (pos hb 0) (pos hb z) ?_ ?_).symm
  · rw [sep,sep,hξ]
  · rw [flip,flip,Matrix.mulVec_neg,hξ]

private theorem divergence_move {x : Point 2} (hT : ∀ i j, DifferentiableAt ℝ (fun x => T x i j) x)
    (L : E →L[ℝ] E) (c : Point 2) (h : ∀ᶠ y in 𝓝 x, ∀ i j, T (c+y) i j = L (T y i j)) (v : Point 2) :
    divergence T (c+x) v = L (divergence T x v) := by
  rw [divergence,divergence,map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← fderiv_comp_add_left]
  have he : (fun y => paired T (c+y) (Pi.single a 1) v) =ᶠ[𝓝 x]
      fun y => L (paired T y (Pi.single a 1) v) := by
    filter_upwards [h] with y hy
    simp only [paired,map_sum,map_smul,hy]
  rw [he.fderiv_eq]
  have hc := L.hasFDerivAt.comp x (paired_differentiable hT (Pi.single a 1) v).hasFDerivAt
  exact congrArg (fun A => A (Pi.single a 1)) hc.fderiv

variable [CompleteSpace E] {C : ℂ → E →L[ℂ] E} {Ω : E} {V : Plane → E →L[ℂ] E}

theorem orbit_differentiable (h : Clock C Ω) (hV : Shifts C V)
    (hT : ∀ i j, Orbit C V fun q => T (point q) i j) {x : Point 2} (hx : 0 < x 0) (i j : Fin 3) :
    DifferentiableAt ℝ (fun x => T x i j) x := by
  have h₁ := ((hT i j).smooth h hV).contDiffAt (Radial.upper_open.mem_nhds (show unpoint x ∈ upper from hx))
  have h₂ := (h₁.comp x unpoint_smooth.contDiffAt).differentiableAt (by simp)
  simpa only [Function.comp_def,point_unpoint] using h₂

theorem oneForm_orbit (h : Clock C Ω) (hV : Shifts C V)
    (hT : ∀ i j, Orbit C V fun q => T (point q) i j) (j : Fin 3) : Orbit C V (oneForm T j) where
  moves q hq s hs y := by
    have hq' : 0 < point q 0 := hq
    let c := spatial y + Pi.single 0 s
    have hc (q : ℝ × Plane) : point (q.1+s,q.2+y) = c + point q := by rw [point_move,add_assoc]
    rw [oneForm,oneForm,hc]
    refine divergence_move (orbit_differentiable h hV hT hq')
      ((V y * cool C s).restrictScalars ℝ) c ?_ _
    have ho : ∀ᶠ x : Point 2 in 𝓝 (point q), 0 < x 0 :=
      (continuous_apply 0).continuousAt.tendsto.eventually_const_lt hq'
    filter_upwards [ho] with x hx i l
    have hm := (hT i l).moves (unpoint x) hx s hs y
    rw [hc,point_unpoint] at hm
    exact hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
