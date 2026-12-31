module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream.Reading
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Count.Balance
import Mathlib.Tactic.Ring

/-! Test the divergence correction by a genuine lattice curl.
The correction vanishes exactly by summation by parts, before
the marked spins or the common denominator are introduced. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Translation

open Critical NonGaussian Real MeasureTheory Stress.Fixed
open Selection.Observation.Estimate
open Discrete (Raw vector)
open Equator.Trace
open Rigid.Special.WallFilter
open Selection.Speed (spacing)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {F : Frame} {n m : ℕ} {Z : Difference.Tensor} {w : Site}
    {x : Fin 2 → Site} {U : Raw} {B : ℝ} {W : Discrete.Window 2}

def force (n : ℕ) (g : Fin 3 → Site → ℝ) (X : Fin 3 → Observable) :=
  ∑ i, Lattice.pair n (g i) (X i)

theorem force_curl (F : Frame) (hf : ∀ y ∉ box n, ∀ i, Ward.curl Z i y = 0) :
    force n (Ward.curl Z) F.defect = force n (Ward.curl Z) F.V := by
  have he (i : Fin 3) :
      Lattice.pair n (Ward.curl Z i) (grad (exp F.t) F.A i) =
        -Lattice.pair (n+1) (Discrete.diff (spacing F.t) i (Ward.curl Z i)) F.A := by
    have h := Count.pair_gradient (spacing F.t) (f := Ward.curl Z i)
      (fun y hy => hf y hy i) F.A i
    rwa [show (spacing F.t).val⁻¹ = exp F.t by simp [spacing,exp_neg]] at h
  have hs (z : Site) : ∑ i, Discrete.diff (spacing F.t) i (Ward.curl Z i) z = 0 := by
    change ∑ i, (spacing F.t).val⁻¹ / 2 * Difference.delta i (Ward.curl Z i) z = 0
    rw [← Finset.mul_sum,show ∑ i, Difference.delta i (Ward.curl Z i) z = 0
      from Ward.solenoidal Z z,mul_zero]
  have h₁ : force n (Ward.curl Z) (grad (exp F.t) F.A) = 0 := by
    simp only [force,he,Finset.sum_neg_distrib]
    unfold Lattice.pair
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul,hs,zero_smul,Finset.sum_const_zero,neg_zero]
  have h₂ (i : Fin 3) : Lattice.pair n (Ward.curl Z i) (F.defect i) =
      Lattice.pair n (Ward.curl Z i) (F.V i) +
        (1/3:ℝ) • Lattice.pair n (Ward.curl Z i) (grad (exp F.t) F.A i) := by
    simp only [defect,Primitive.defect,Pi.add_apply,Pi.smul_apply,Lattice.pair,
      QFTInfra.LatticeMaximalCorrelation.shift_add,QFTInfra.LatticeMaximalCorrelation.shift_smul,
      smul_add,Finset.sum_add_distrib,Finset.smul_sum,smul_comm (1/3:ℝ)]
  unfold force at h₁ ⊢
  simp only [h₂,Finset.sum_add_distrib,← Finset.smul_sum,h₁,smul_zero,add_zero]

theorem force_ratio (F : Frame) (w : Site) (n : ℕ) (g : Fin 3 → Site → ℝ)
    {X : Fin 3 → Observable} (hx : ∀ i, IsBoundedObservable (X i)) :
    F.traceRatio w (force n g X) =
      ∑ i, ∑ y ∈ box n, g i y * F.traceRatio w (QFTInfra.LatticeMaximalCorrelation.shift y (X i)) := by
  have h (i : Fin 3) : IsBoundedObservable (Lattice.pair n (g i) (X i)) :=
    IsBoundedObservable.finsetSum _ (fun z => ((hx i).translate z).smul _) _
  rw [force,traceRatio_sum F w _ h]
  exact Finset.sum_congr rfl fun i _ => F.traceRatio_pair w n (g i) (hx i)

def divisor (F : Frame) (w : Site) := ∫ σ, traceWord w σ ∂F.ν.toMeasure

theorem pair_ratio (F : Frame) (w y : Site) (X : Observable) :
    Discrete.moment F.ν (fun _ => 0) ![0,w] X y / divisor F w =
      F.traceRatio w (QFTInfra.LatticeMaximalCorrelation.shift y X) := by
  simp only [Discrete.moment,traceRatio,traceWord,divisor,Pi.mul_apply,Fin.prod_univ_two,
    Matrix.cons_val_zero,Matrix.cons_val_one,Selection.Observation.Estimate.Single.spin,
    QFTInfra.LatticeMaximalCorrelation.shift,Function.comp_apply,QFTInfra.LatticeMaximalCorrelation.translate,add_zero]

theorem gradient_ratio (hν : IsFreeBoundaryState betaChi F.ν)
    (hu : Construction.Mesh.Local F.ν U m B) (hV : F.V = vector (spacing F.t) U)
    (hv : ∀ i, IsBoundedObservable (F.V i)) (hd : ∀ i, IsBoundedObservable (F.defect i))
    (hw : Ward.Rigid (spacing F.t) W ![0,w] (box n))
    (hz : W.v ![0,w] = Ward.curl Z) :
    Tail.gradient F.ν (spacing F.t) U (fun _ => 0) W ![0,w] / divisor F w =
      -((exp F.t)^3)⁻¹ *
        ∑ i, ∑ y ∈ box n, W.v ![0,w] i y * F.traceRatio w (QFTInfra.LatticeMaximalCorrelation.shift y (F.defect i)) := by
  have he : force n (W.v ![0,w]) F.defect = force n (W.v ![0,w]) F.V := by
    rw [hz]
    exact force_curl F (by rw [← hz]; exact hw.support)
  rw [Ward.gradient_eq hν hu hw,← force_ratio F w n _ hd,he,force_ratio F w n _ hv,
    ← hV,Finset.sum_comm (s := box n),mul_div_assoc,Finset.sum_div]
  simp only [Finset.sum_div,mul_div_assoc,pair_ratio,spacing,exp_neg,inv_pow]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Translation
end
