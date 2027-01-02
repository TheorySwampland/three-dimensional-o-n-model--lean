module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Reading

/-! A covariant perturbation of the two endpoints gives a covariant variation of their inverse. The argument uses both copies of the very same dual. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam

open Finset Network Network.Flow
open Recovery.Letter.Restart.Symmetry (Group3)
open Acceleration.Start.Transfer (Pair)
open Rigid (pairNodes pairSign transformed)
open Calibration.Symmetry
open scoped Classical

variable {κ : Type} {F : Frame κ} {g : Group3} {D : Pair F → ℝ}

local notation "sign" => pairSign F g
local notation "X" => fun i => transformed g (pairNodes F i)
local notation "Y" => pairNodes F

theorem pair_square (F : Frame κ) (g : Group3) (i : Pair F) :
    pairSign F g i * pairSign F g i = 1 := by
  rw [pairSign,mul_mul_mul_comm,Cube.square,Cube.square,mul_one]

theorem unmove {i j : Pair F} (h : X i = X j) : Y i = Y j :=
  Prod.ext (Rigid.unturn g (congrArg Prod.fst h)) (Rigid.unturn g (congrArg Prod.snd h))

set_option maxHeartbeats 1200000 in
theorem contract (hf : Fit F) (hD : Rigid.Fixed F D g) (B : Pair F → ℝ)
    (hb : ∀ i j, Y i = Y j → B i = B j)
    (ht : ∀ i j, X i = Y j → B i = sign i * B j) :
    Rigid.Fixed F (fun i => ∑ j : Pair F, D (j.1,i.2) * D (i.1,j.2) * B j) g := by
  intro V
  let p (i : Pair F × Pair F) := B i.2 * (sign i.1 * V (X i.1).1 (X i.1).2)
  let q (i : Pair F × Pair F) := B i.2 * V (Y i.1).1 (Y i.1).2
  have h : (∑ i, crossing F D i * p i) = 1 * ∑ i, crossing F D i * q i := by
    refine Rigid.weighted (crossing F D) (crossing F D)
      (fun i => sign i.1 * sign i.2)
      (fun i => (X i.1,X i.2)) (fun i => (Y i.1,Y i.2)) 1 p q
      ?_ (exchanged hD) ?_ ?_ ?_
    · intro i
      rw [mul_mul_mul_comm,pair_square,pair_square,mul_one]
    · intro i j hij
      have h₁ : X i.1 = X j.1 := congrArg Prod.fst hij
      have h₂ := unmove (F := F) (g := g) (i := i.2) (j := j.2) (congrArg Prod.snd hij)
      unfold p
      rw [Rigid.pair_signs g hf (unmove h₁),Rigid.pair_signs g hf h₂,hb _ _ h₂,h₁]
    · intro i j hij
      have h₁ : Y i.1 = Y j.1 := congrArg Prod.fst hij
      unfold q
      rw [hb i.2 j.2 (congrArg Prod.snd hij),h₁]
    intro i j hij
    have h₁ : X i.1 = Y j.1 := congrArg Prod.fst hij
    unfold p q
    rw [ht i.2 j.2 (congrArg Prod.snd hij),h₁,one_mul]
    ac_rfl
  rw [one_mul,Fintype.sum_prod_type (fun i => crossing F D i * p i),
    Fintype.sum_prod_type (fun i => crossing F D i * q i)] at h
  simpa only [crossing,p,q,sum_mul,mul_assoc] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam
end
