module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Cell

/-! Add a centered perturbation to the full child table and realize the
result on its enlarged inner box. No positivity is required of the
perturbation itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration

open Finset Reference Carrier
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A : Type} [Fintype A] {m M r : ℕ} {K : Channel (width m) A}
    {hc : Meet.Mixing.Interior K} {β : Group3 →* Equiv.Perm A} {D : ℝ}

structure Plan (β : Group3 →* Equiv.Perm A) (hc : Meet.Mixing.Interior K)
    (r M : ℕ) (D : ℝ) where
  change : ℕ → Word A m → A → ℝ
  old : Tier.Respects β K
  support : Spin.Central m r (rule hc)
  inner : ∀ i, Inner r (change i)
  symmetric : ∀ i, Equivariant β (change i)
  centered : ∀ i w, ∑ a, change i w a = 0
  small : ∀ i w a, |change i w a| ≤ (rule hc 0 w).mass a / 2
  bound : ∀ i w a, |change i w a| ≤ D * (((width m:ℝ)^M)⁻¹)^i

namespace Plan

variable (p : Plan β hc r M D)

theorem half (i : ℕ) (w : Word A m) (a : A) :
    (rule hc 0 w).mass a / 2 ≤ (rule hc 0 w).mass a + p.change i w a := by
  linarith only [(abs_le.mp (p.small i w a)).1]

def row (i : ℕ) (w : Word A m) : Law A where
  mass a := (rule hc 0 w).mass a + p.change i w a
  positive a := (half_pos ((rule hc 0 w).positive a)).trans_le (p.half i w a)
  total := by rw [sum_add_distrib,(rule hc 0 w).total,p.centered,add_zero]

theorem central (i : ℕ) : Spin.Central m r (fun _ => p.row i) := by
  intro _ w v h
  ext a
  change (rule hc 0 w).mass a + p.change i w a = (rule hc 0 v).mass a + p.change i v a
  rw [p.support 0 w v h,p.inner i w v h a]

theorem equivariant (i : ℕ) : Equivariant β (fun w => (p.row i w).mass) :=
  fun g w a => congrArg₂ (· + ·) (equivariant_rule hc p.old g w a) (p.symmetric i g w a)

variable [Nonempty A]

def build : Series β hc M ((Fintype.card A:ℝ)*D) where
  channel i := realize (p.row i) r
  interior i := Calibration.interior (p.row i) r
  respects i := by
    refine respects_of_rule (Calibration.interior (p.row i) r) ?_
    simp only [realize_rule _ (p.central i)]
    exact p.equivariant i
  half i w a := by
    rw [realize_rule _ (p.central i)]
    exact p.half i w a
  rows i w := by
    rw [realize_rule _ (p.central i)]
    simp only [row,add_sub_cancel_left]
    refine (sum_le_sum (s := univ) (fun a _ => p.bound i w a)).trans_eq ?_
    rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc]

theorem mass (i : ℕ) (w : Word A m) (a : A) :
    (rule (p.build.interior i) 0 w).mass a = (rule hc 0 w).mass a + p.change i w a := by
  change (rule (Calibration.interior (p.row i) r) 0 w).mass a = _
  rw [realize_rule _ (p.central i)]
  rfl

theorem active (i : ℕ) : (p.build.channel i).cell = box (m-r) := rfl

end Plan

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration
end
