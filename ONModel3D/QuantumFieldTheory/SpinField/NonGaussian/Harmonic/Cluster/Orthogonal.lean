module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cluster.Rotation

/-! The three coordinate plane rotations and central inversion give the full orthogonal action on every real harmonic configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cluster

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (Normal shift)
open Half (observable observable_map observable_local observable_cont)
open scoped Topology
variable {α : Type*} {f : Filter α} {v : α → ℕ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t C D K : ℝ}
  {k l r R : ℕ} {q : Fin k → Label} {b : Fin k → Fin 2}
  {x : Fin k → Site} {y : Fin l → Site} {X : Config 2 k} {Y : Config 2 l}
  {a d : Site}

open Insertion (eval Tag)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (planeConfigRotation planeRotation
  planeRotation_orthogonal rotationPointEquiv exists_planeRotation_product)
variable {Q : Matrix (Fin 3) (Fin 3) ℝ} [f.NeBot]

theorem proper (h : Limit.Joint ν η f v) (hη : 0 < η) (hη' : η < 1/8)
    (a : Fin k → Tag) (hx : Function.Injective X) (hQ : Q.transpose * Q = 1) (hd : Q.det = 1) :
    eval ν f v a (fun r => Q.mulVec (X r)) = eval ν f v a X := by
  obtain ⟨u,r,s,rfl⟩ := exists_planeRotation_product hQ hd
  let R := planeConfigRotation (n := k) 1 2 (by decide)
  let S := planeConfigRotation (n := k) 0 1 (by decide)
  have h₁ : Function.Injective (R s X) := Angle.rotated_injective _ _ hx
  have h₂ : Function.Injective (S r (R s X)) := Angle.rotated_injective _ _ h₁
  simp only [← Matrix.mulVec_mulVec]
  exact (plane h hη hη' a h₂ (by decide : (1:Fin 3) ≠ 2) u).trans
    ((plane h hη hη' a h₁ (by decide : (0:Fin 3) ≠ 1) r).trans
      (plane h hη hη' a hx (by decide : (1:Fin 3) ≠ 2) s))

theorem inversion (h : Limit.Joint ν η f v) (a : Fin k → Tag) (hx : Function.Injective X) :
    eval ν f v a (fun r => -X r) = eval ν f v a X :=
  Angle.cubic h (Equiv.refl _) (fun _ => -1) (fun _ => Or.inr rfl) a hx _
    (fun _ _ he => hx (neg_injective he)) (fun _ _ => by simp)

theorem orthogonal (h : Limit.Joint ν η f v) (hη : 0 < η) (hη' : η < 1/8)
    (a : Fin k → Tag) (hx : Function.Injective X) (hQ : Q.transpose * Q = 1) :
    eval ν f v a (fun r => Q.mulVec (X r)) = eval ν f v a X := by
  have hd : Q.det^2 = 1 := by
    simpa only [sq,Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] using congrArg Matrix.det hQ
  rcases sq_eq_one_iff.mp hd with hd|hd
  · exact proper h hη hη' a hx hQ hd
  have hr := proper h hη hη' a hx (Q := -Q) (by simp [hQ]) (by norm_num [Matrix.det_neg,hd])
  simp only [Matrix.neg_mulVec] at hr
  exact (inversion h a ((rotationPointEquiv Q hQ).injective.comp hx)).symm.trans hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cluster
end
