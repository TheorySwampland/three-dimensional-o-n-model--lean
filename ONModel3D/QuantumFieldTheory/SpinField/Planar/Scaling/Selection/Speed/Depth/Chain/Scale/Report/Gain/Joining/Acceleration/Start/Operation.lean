module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Joint

/-! Reverse differentiation of a graph with explicit coefficients. The retained graph changes weight at each step. Differentiate the scalar coefficients separately and convolve the insertion with the remaining series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

/-- The graph maps for one step. The first index is the number of derivatives
already taken. The second index on insert is the Taylor degree of the kernel. -/
structure Operation (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] where
  relax : ℕ → G →L[ℝ] G
  insert : ℕ → ℕ → G →L[ℝ] G

namespace Operation

open Finset

variable (D : Operation G)

def step (k : ℕ) (P : ℕ → V [×l]→L[ℝ] G) (m : ℕ) : V [×l]→L[ℝ] G :=
  ((m+1:ℕ):ℝ) • (D.relax k).compContinuousMultilinearMap (P (m+1)) +
    ∑ i ∈ range (m+1), (D.insert k i).compContinuousMultilinearMap (P (m-i))

theorem step_apply (k : ℕ) (P : ℕ → V [×l]→L[ℝ] G) (m : ℕ) (v : Fin l → V) :
    D.step k P m v = ((m+1:ℕ):ℝ) • D.relax k (P (m+1) v) +
      ∑ i ∈ range (m+1), D.insert k i (P (m-i) v) := by
  rw [step,_root_.add_apply,_root_.smul_apply,_root_.sum_apply]
  rfl

def jet (P : V [×l]→L[ℝ] G) : ℕ → ℕ → V [×l]→L[ℝ] G
  | 0 => fun m => if m = 0 then P else 0
  | k+1 => D.step k (jet P k)

theorem jet_origin (P : V [×l]→L[ℝ] G) : D.jet P 0 0 = P := by
  simp only [jet,↓reduceIte]

theorem jet_successor (P : V [×l]→L[ℝ] G) (k m : ℕ) (v : Fin l → V) :
    D.jet P (k+1) m v = ((m+1:ℕ):ℝ) • D.relax k (D.jet P k (m+1) v) +
      ∑ i ∈ range (m+1), D.insert k i (D.jet P k (m-i) v) :=
  D.step_apply k (D.jet P k) m v

/-- At most one new site can be registered by each derivative. -/
structure Local (cut : ℕ → Submodule ℝ G) : Prop where
  relax : ∀ k m x, x ∈ cut m → D.relax k x ∈ cut (m+1)
  insert : ∀ k i m x, x ∈ cut m → D.insert k i x ∈ cut (m+1)

theorem jet_mem {cut : ℕ → Submodule ℝ G} (hd : D.Local cut)
    (P : V [×l]→L[ℝ] G) (k m : ℕ) (v : Fin l → V) (hp : P v ∈ cut l) :
    D.jet P k m v ∈ cut (l+k) := by
  induction k generalizing m with
  | zero =>
    simp only [jet]
    split
    · exact hp
    · exact (cut _).zero_mem
  | succ k ih =>
    rw [jet_successor]
    exact (cut _).add_mem ((cut _).smul_mem _ (hd.relax k _ _ (ih _)))
      ((cut _).sum_mem fun i _ => hd.insert k i _ _ (ih _))

end Operation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
