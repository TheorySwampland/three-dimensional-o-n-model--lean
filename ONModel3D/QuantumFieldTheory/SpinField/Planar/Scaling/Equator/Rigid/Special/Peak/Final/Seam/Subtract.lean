module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Defect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Flux
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Time.Comparison
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Express a difference of counterterms as the flux of the difference frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open Selection.Speed (spacing)
open QFTInfra.Foundation (Point radius)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {F G : Frame} {X Y : Observable} {u v t s a b c d L R : ℝ} {w : Window}
    {x y : Point 2} {z : Site} {f g ω ψ : Point 2 → ℝ}

open Selection.Observation.Estimate.Discrete (Raw tensor vector vector_sub)
open WallFilter (grad_sub)
open WallFilter.Lattice (pair_sub)
open Equator.Quiet.Profile.Insertion (Entries Edge)
variable {U V : Raw} {M K H : ℝ}

def subtract (F G : Frame) := {F with A := F.A - G.A, V := F.V - G.V}

theorem vector_scale (s t : ℝ) (U : Raw) :
    vector (spacing (t+s)) U = (exp s)^4 • vector (spacing t) U := by
  funext i
  simp only [vector,spacing,exp_neg,inv_inv,exp_add,mul_pow,Pi.smul_apply,smul_smul]
  rw [mul_comm]

theorem vector_difference (h : F.V = vector (spacing F.t) U)
    (k : G.V = vector (spacing F.t) V) :
    (subtract F G).V = vector (spacing (subtract F G).t) (U-V) := by
  funext i
  simp only [subtract,h,k,Pi.sub_apply,vector_sub]

theorem subtract_defect (h : G.t = F.t) :
    (subtract F G).defect = F.defect - G.defect := by
  simp only [Frame.defect,Primitive.defect,subtract,h,grad_sub,smul_sub]
  abel

theorem subtract_flux (h : G.t = F.t) (u : ℝ) :
    (subtract F G).flux u = F.flux u - G.flux u := by
  rw [Frame.flux,subtract_defect h,Frame.flux,Frame.flux]
  have hp : G.position = F.position := by
    funext z i
    rw [Frame.position,Frame.position,h]
  have he : G.clip u = F.clip u := by funext z; simp only [Frame.clip,hp,h]
  have he' : (subtract F G).clip u = F.clip u := rfl
  rw [he,he']
  simp only [subtract,Frame.extent,Count.flux,h,
    Pi.sub_apply,pair_sub,Finset.sum_sub_distrib]
  abel

theorem subtract_count (E : Count.Estimate F.ν) (ht : G.t = F.t) (hn : G.ν = F.ν)
    (hF : IsScalarProbe (F.flux u)) (hG : IsScalarProbe (G.flux u)) :
    (subtract F G).count u = F.count u - G.count u := by
  rw [Frame.count,subtract_flux ht,Frame.count,Frame.count,hn]
  exact E.test.beta_sub hF hG

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
