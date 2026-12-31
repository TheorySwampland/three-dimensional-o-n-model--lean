module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross.Noise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross.Push

/-! Relabel the reports by a fixed equivalence and record the
initial window on the second coordinate. Agreement of the prior
and each individual row determines the joint pushforward. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross

open WordJet (Direction)
open PowerSeries Finset
open UniqueCFT.Report (Law)
open scoped Classical

variable {Ω B A : Type} [Fintype Ω] [Fintype B] [Fintype A]

    {I : Type} [Fintype I] {p : Ω → ℝ} {r : I → ℝ}
    {u : Ω → I} {K : Ω → Law B} {Q : I → Law A}

def pair (p : Ω → ℝ) (K : Ω → Law B) (x : B × Ω) :=
  p x.2 * (K x.2).mass x.1

theorem join (h : Push p r u) (e : B ≃ A)
    (he : ∀ x b, (K x).mass b = (Q (u x)).mass (e b)) :
    Push (pair p K) (pair r Q) (Prod.map e u) := by
  intro f
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm]
  conv_rhs => rw [sum_comm]
  simp only [pair,Prod.map_apply,mul_assoc,← mul_sum,he]
  refine Eq.trans (sum_congr rfl fun x _ => ?_) (h (fun z => ∑ a, (Q z).mass a * f (a,z)))
  rw [Equiv.sum_comp e (fun a => (Q (u x)).mass a * f (a,u x))]

variable {Z : Type} [Fintype Z]

theorem join_noise (h : Push p r u) (e : B ≃ Z × A) (s : Law Z)
    (he : ∀ x b, (K x).mass b = s.mass (e b).1 * (Q (u x)).mass (e b).2) :
    Push (pair p K) (noise s (pair r Q)) (Prod.map e u) := by
  intro f
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm]
  conv_rhs => rw [sum_comm]
  let G := fun z => ∑ a : Z × A, s.mass a.1 * (Q z).mass a.2 * f (a,z)
  refine Eq.trans ?_ ((h G).trans ?_)
  · refine sum_congr rfl fun x _ => ?_
    dsimp only [G]
    rw [mul_sum,← Equiv.sum_comp e]
    exact sum_congr rfl fun y _ => by rw [pair,he,Prod.map_apply,mul_assoc]
  refine sum_congr rfl fun z _ => ?_
  dsimp only [G]
  rw [mul_sum]
  exact sum_congr rfl fun y _ => by simp only [pair,noise]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross
end
