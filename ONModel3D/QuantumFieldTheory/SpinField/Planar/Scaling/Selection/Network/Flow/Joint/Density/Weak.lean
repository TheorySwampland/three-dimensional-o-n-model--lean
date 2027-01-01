module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Symbol

/-! Unordered shell sums in the finite real coefficient algebra are tested by scalar functionals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Finset Module
open scoped Classical

variable {J ι : Type} [CommRing J] [Algebra ℝ J]
    {a b : ℕ → J} {s t : J}

def Sums (a : ℕ → J) (s : J) : Prop := ∀ μ : Dual ℝ J, HasSum (fun n => μ (a n)) (μ s)

namespace Sums

theorem unique (ha : Sums a s) (hb : Sums a t) : s = t := by
  refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff ℝ _).mp fun μ => ?_)
  rw [map_sub,sub_eq_zero]
  exact (ha μ).unique (hb μ)

theorem add (ha : Sums a s) (hb : Sums b t) : Sums (fun n => a n + b n) (s+t) := by
  intro μ
  simp only [map_add]
  exact (ha μ).add (hb μ)

theorem sub (ha : Sums a s) (hb : Sums b t) : Sums (fun n => a n - b n) (s-t) := by
  intro μ
  simp only [map_sub]
  exact (ha μ).sub (hb μ)

theorem left (ha : Sums a s) (z : J) : Sums (fun n => z * a n) (z*s) :=
  fun μ => ha (μ.comp (LinearMap.mul ℝ J z))

theorem right (ha : Sums a s) (z : J) : Sums (fun n => a n * z) (s*z) := by
  simp only [mul_comm _ z]
  exact ha.left z

theorem map {K : Type} [CommRing K] [Algebra ℝ K]
    (ha : Sums a s) (L : J →ₗ[ℝ] K) : Sums (fun n => L (a n)) (L s) :=
  fun μ => ha (μ.comp L)

theorem sum {f : ι → ℕ → J} {g : ι → J} (u : Finset ι) (hf : ∀ i ∈ u, Sums (f i) (g i)) :
    Sums (fun n => ∑ i ∈ u, f i n) (∑ i ∈ u, g i) := by
  intro μ
  simp only [map_sum]
  exact hasSum_sum fun i hi => hf i hi μ

theorem congr (ha : Sums a s) (he : ∀ n, a n = b n) : Sums b s := funext he ▸ ha

end Sums

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
