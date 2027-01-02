module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Read.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph.Matrix
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare two formal matrix inverses after evaluation. Both readings have a multiplicative defect, even when the input matrices are known exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Gate

open Filter Finset Real WordJet PowerSeries
open Meet.Graph (Entries)
open scoped Classical Topology

variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {p : Read.Budget k}
    {F A G B : Matrix I I Direction} {K L W : ℝ}

local notation "n" => (Fintype.card I : ℝ)

def seen (p : Read.Budget k) (F : Matrix I I Direction) := F.map (Read.value k p.t)

omit [Fintype I] [DecidableEq I] in
theorem bound (hf : Entries (testNorm k p.radius) F K) :
    Entries realNorm (seen p F) K :=
  fun i j => (Read.bound p.wide _ _ _).trans (hf i j)

theorem residual (h : F*B = 1)
    (hf : Entries (testNorm k p.radius) F K) (hb : Entries (testNorm k p.radius) B L) :
    Entries realNorm (1 - seen p F * seen p B) (n * (p.E * (K*L))) := by
  intro i j
  have hs : (1 : Matrix I I ℝ) i j = ∑ x, Read.value k p.t (F i x * B x j) := by
    rw [← Read.sum,← Matrix.mul_apply,h]
    by_cases he : i = j
    · simp [Matrix.one_apply,he,Read.one]
    simp [he,Read.value,WordJet.read]
  rw [Matrix.sub_apply,hs,Matrix.mul_apply,← sum_sub_distrib,realNorm_eq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => p.E*(K*L)) ?_).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul])
  intro x _
  rw [abs_sub_comm]
  exact (Read.product p.wide k p.t _ _).trans (mul_le_mul (p.trunc.trans p.relative)
    (mul_le_mul (hf i x) (hb x j) (apply_nonneg ..) ((apply_nonneg ..).trans (hf i x)))
    (mul_nonneg (apply_nonneg ..) (apply_nonneg ..)) p.nonneg)

theorem inverse (hF : F*B = 1) (hA : G*A = 1)
    (hf : Entries (testNorm k p.radius) F K) (ha : Entries (testNorm k p.radius) A K)
    (hb : Entries (testNorm k p.radius) B L) (hg : Entries (testNorm k p.radius) G L)
    (hd : Entries realNorm (seen p F - seen p A) (p.E*W)) :
    Entries realNorm (seen p G - seen p B) (p.E * (n^2 * L^2 * (2*K+W))) := by
  have h₁ := (bound hg).mul ((residual hF hf hb).add (hd.mul (bound hb)))
  have h₂ := (residual hA hg ha).mul (bound hb)
  have hh := h₁.add (show Entries realNorm (-((1-seen p G*seen p A)*seen p B))
      (n*(n*(p.E*(L*K))*L)) from fun i j => by
    rw [Matrix.neg_apply,map_neg_eq_map]; exact h₂ i j)
  have hi : seen p G * ((1-seen p F*seen p B)+(seen p F-seen p A)*seen p B)
      + -((1-seen p G*seen p A)*seen p B) = seen p G-seen p B := by
    rw [sub_mul,sub_add_sub_cancel,mul_sub,mul_one,← mul_assoc,sub_mul,one_mul,← sub_eq_add_neg]
    abel
  rw [hi] at hh
  exact fun i j => (hh i j).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Gate
end
