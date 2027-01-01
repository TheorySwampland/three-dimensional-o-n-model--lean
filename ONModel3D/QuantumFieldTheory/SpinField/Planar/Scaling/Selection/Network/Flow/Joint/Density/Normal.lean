module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Boundary

/-! The transpose of the measured point columns separates the point channel and retains its color symmetry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Critical
open Stress.Fusion.Odd
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Mobius.Table (Kit)
open scoped Classical

variable {Q : FieldLaw 2} {Δ : ℝ} {κ τ : Type} [Fintype κ]
    {F : Frame κ} {N : Tuning κ} {k : Kit κ}
    {f : (κ → ℝ) →L[ℝ] space Q Δ} {g : space Q Δ →L[ℝ] κ → ℝ}
    {D : (κ → ℝ) →L[ℝ] κ → ℝ}

def normal (g : space Q Δ →L[ℝ] κ → ℝ) (c : Fin 2) (i : κ) : ℝ :=
  g (Magnet.state (normalizedKernel Q) Δ c) i

theorem separates {B r : ℝ} {e : (Fin 2 → ℝ) →L[ℝ] space Q Δ}
    (hc : Channel (B^Δ • radial (normalizedKernel Q) Δ B) f g D e (1/2))
    (he : ∀ c, e (Pi.single c 1) = r • Magnet.state (normalizedKernel Q) Δ c)
    (x : Fin 2 → ℝ) (h : ∀ c, ∑ j, normal g c j * g (e x) j = 0) : x = 0 := by
  let A := g.comp e
  have hv (c : Fin 2) : ∑ j, entry j c A * A x j = 0 := by
    have hh (j : κ) : entry j c A = g (e (Pi.single c 1)) j := by
      rw [entry_apply]
      exact congrArg (fun y => g (e y) j) (by ext i; simp [Pi.single_apply])
    simp only [hh, A, ContinuousLinearMap.comp_apply]
    rw [he c,map_smul]
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
    exact (congrArg (r * ·) (h c)).trans (mul_zero _)
  have hs : ∑ j, A x j * A x j = 0 := by
    have ha (j : κ) : A x j * A x j = ∑ c, x c * (entry j c A * A x j) := by
      nth_rw 1 [apply_eq_sum A x j]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ => by rw [mul_comm _ (x c),mul_assoc]
    simp only [ha]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,hv,mul_zero,Finset.sum_const_zero]
  refine hc.read_injective (show A x = A 0 from ?_)
  rw [map_zero]
  exact funext fun j => mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (A x i))).mp hs j (Finset.mem_univ _))

theorem reset_valid (hr : Realization F N (normalizedKernel Q) Δ k f g D) :
    Realization F {N with normal := normal g} (normalizedKernel Q) Δ k f g D :=
  ⟨hr.geometry,hr.linear,hr.small,hr.fit,hr.soft,
    ⟨hr.paid.bridge,hr.paid.vacuum,hr.paid.point,hr.paid.probe,hr.paid.outer,
      hr.paid.long,hr.paid.fine,hr.paid.apart,hr.paid.soft⟩,hr.prints⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
