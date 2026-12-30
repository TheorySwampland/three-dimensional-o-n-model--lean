module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Linear.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Score.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Contract
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Tensor readings on the physical grid. The cell volume cancels the
third power of the inverse spacing before summing their predictions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Linear

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh Response
open Selection.Observation.Estimate.Discrete.Common
open QFTInfra.LatticeMaximalCorrelation (shift)
open Filter
open Selection.Observation.Estimate.Discrete (Raw)
open Stress (Tensor)
open Score (assemble)

structure Entries (n : ℕ) (U : Raw) (D : ℝ) : Prop where
  bounded : ∀ i j, IsBoundedObservable (fun σ => U σ i j)
  support : ∀ i j, DependsOn (fun σ => U σ i j) (box n : Set Site)
  price : ∀ i j, (n:ℝ)^3 * prediction (fun σ => U σ i j) n ≤ D

def read (n : ℕ) (U : Raw) (T : Site → Tensor) : Observable :=
  ∑ x ∈ box (3*n), shift x (fun σ => contraction (T x) (U σ))

def strain (n : ℕ) (B : Stokes.Potential) (x : Site) :=
  Stress.strain (Stokes.velocity B) (Stress.position (mesh n) x)

variable {n : ℕ} {U V : Raw} {D : ℝ}

theorem read_eq (hn : 0 < n) (U : Raw) (T : Site → Tensor) :
    read n U T = assemble n (fun x => (n:ℝ)^3 • (fun σ => contraction (T x) (U σ) : Observable)) := by
  rw [Score.assemble]
  simp only [QFTInfra.LatticeMaximalCorrelation.shift_smul,← Finset.smul_sum,smul_smul,
    mesh_val hn,inv_pow,inv_mul_cancel₀ (by positivity : (n:ℝ)^3 ≠ 0),one_smul,read]

theorem read_sub (n : ℕ) (U V : Raw) (T : Site → Tensor) :
    read n (U - V) T = read n U T - read n V T := by
  funext σ
  simp only [read,Finset.sum_apply,QFTInfra.LatticeMaximalCorrelation.shift,
    Function.comp_apply,Pi.sub_apply,contraction,Matrix.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem read_sub_left (n : ℕ) (U : Raw) (T S : Site → Tensor) :
    read n U (T - S) = read n U T - read n U S := by
  funext σ
  simp only [read,Finset.sum_apply,QFTInfra.LatticeMaximalCorrelation.shift,
    Function.comp_apply,Pi.sub_apply,contraction,Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib]

theorem Entries.contract (hu : Entries n U D) (T : Tensor) :
    IsBoundedObservable (fun σ => contraction T (U σ)) ∧
      DependsOn (fun σ => contraction T (U σ)) (box n : Set Site) := by
  let F (i j : Fin 3) : Observable := T i j • (fun σ => U σ i j)
  have he : (fun σ => contraction T (U σ)) = ∑ i, ∑ j, F i j := by
    funext σ
    simp only [contraction,F,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  constructor
  · rw [he]
    exact IsBoundedObservable.finsetSum _ (fun i =>
      IsBoundedObservable.finsetSum _ (fun j => (hu.bounded i j).smul _) _) _
  intro σ τ h
  have e : U σ = U τ := Matrix.ext fun i j => hu.support i j h
  exact congrArg (contraction T) e

theorem Entries.read_bounded (hu : Entries n U D) (T : Site → Tensor) :
    IsBoundedObservable (read n U T) :=
  IsBoundedObservable.finsetSum _ (fun x => (hu.contract (T x)).1.translate x) _

theorem read_price : ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    ∀ {U : Raw} {T : Site → Tensor} {K D : ℝ} {r : ℕ},
      16*n ≤ r → 0 ≤ D → Entries n U D → 0 ≤ K →
      (∀ x ∈ box (3*n), ∀ i j, |T x i j| ≤ K) →
      prediction (read n U T) r ≤ C * D * K := by
  obtain ⟨C,hC,ht⟩ := shift_price
  refine ⟨729*C*9,by positivity,?_⟩
  filter_upwards [ht,eventually_gt_atTop 0] with n ht' hn U T K D r hr hD hu hK hT
  rw [read_eq hn,show 729*C*9*D*K = 729*(C*(9*D*K)) by ring]
  refine Score.assemble_price hn (by positivity) (fun x => (hu.contract (T x)).1.smul _)
    fun x hx => ?_
  obtain ⟨hb,hs⟩ := hu.contract (T x)
  have he := ht' hr hx hb hs
  rw [QFTInfra.LatticeMaximalCorrelation.shift_smul,prediction_smul,abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left
    (Stokes.contracted U (T x) hK hn (hT x hx) hu.bounded hu.price) hC.le))
    (by positivity : 0 ≤ (n:ℝ)^3)).trans_eq ?_
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Linear
end
