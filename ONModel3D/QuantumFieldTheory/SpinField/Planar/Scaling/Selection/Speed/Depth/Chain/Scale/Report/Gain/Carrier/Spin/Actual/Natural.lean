module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Covariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Class
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Symmetric
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Action
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The tagged rule respects the cube group and the colors. Changes which
move with the spins are colored, and the uniform letter law is fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Finset MeasureTheory Reference
open Critical Stress.Fixed Meet StatisticalMechanics.PhaseDiagram
open Recovery.Letter (Word Tag.Color Tag.Bits)
open Recovery.Letter.Restart.Symmetry (Group3 Signed Space site digit bits tagged Adapted Arranged
  Invariant)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Meet.Restart
open UniqueCFT.Report (Law)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

theorem site_origin (u : Space) : site u 0 = 0 := by
  have := site_smul' u 0 0
  rwa [zero_smul,zero_smul] at this

/-- The rule without the letter at the origin is natural. -/
theorem natural_omit {A : Type} [Fintype A] {q r n : ℕ} {ψ : RealTest}
    {f : Recovery.Letter.Piece.Row q r → RealTest}
    {R : Recovery.Letter.Tag.Vector (Recovery.Letter.Piece.Row q r) → Law A}
    {φ : Group3 →* Equiv.Perm A} {g : ↥(box n) → RealTest} (h : Adapted f R φ) (hψ : Invariant ψ)
    (hg : Arranged g) (e : Recovery.Letter.Tag.Gain) (freq : ℝ) (m : ℕ) (z t : ℝ)
    (hc : Mixing.Interior (Tagged.Omit.channel ψ f R e freq g m z t)) :
    Natural (bits φ) (Terminal.rule hc) := by
  intro u i y b
  let K := Tagged.Omit.channel ψ f R e freq g m z t
  let b₀ : A × Tag.Bits := y ⟨0,Construction.WallGate.origin_mem m⟩
  let x (s : Site) : A × Tag.Bits := if hs : s ∈ box m then y ⟨s,hs⟩ else b₀
  have hx (s : ↥(box m)) : x s.val = y s := dite_eq_left s.property
  have hk := Tagged.Omit.kernel h hψ hg e freq m z t u⁻¹ x 0 b
  have h₁ : K.input x (site (u⁻¹).1 0) = y ∘ Terminal.cell hc := by
    funext j
    change x (width m • site (u⁻¹).1 0+j.val) = y (Terminal.cell hc j)
    rw [site_origin,smul_zero,zero_add]
    exact hx (Terminal.cell hc j)
  have h₂ : K.input (Layer.relabel (site (u⁻¹).1) (bits φ u⁻¹) x) 0 =
      carryWord (bits φ) u m y ∘ Terminal.cell hc := by
    funext j
    change (bits φ u⁻¹).symm (x (site (u⁻¹).1 (width m • 0+j.val))) =
      bits φ u (y ((digit u.1 m).symm (Terminal.cell hc j)))
    have h₃ : (bits φ u⁻¹).symm = bits φ u := by
      rw [map_inv]
      exact (bits φ u).symm_symm
    have h₄ : ((digit u.1 m).symm (Terminal.cell hc j)).val = site (u⁻¹).1 j.val := by
      change (site u.1).symm j.val = site u.1⁻¹ j.val
      rw [map_inv]
      rfl
    rw [h₃,smul_zero,zero_add,← h₄,hx]
  have h₅ : (bits φ u⁻¹).symm b = bits φ u b := by
    rw [map_inv]
    exact congrFun (congrArg DFunLike.coe (bits φ u).symm_symm) b
  change (K.rule (carryWord (bits φ) u m y ∘ Terminal.cell hc)).mass (bits φ u b) =
    (K.rule (y ∘ Terminal.cell hc)).mass b
  rw [← h₁,← h₂,← h₅]
  exact hk

/-- A color motion of the spins, together with its action on the tags. -/
theorem turn_tag (g : Tag.Color) {U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2} (hU : g.Acts U) :
    ∃ a : Group3, (∀ σ, turn a σ = rotateConfig U σ) ∧
      ∀ b : Tag.Bits, Signed.action Bool.not (fun b => Bool.not_not b) a.2 b = g.bits b := by
  let s : Recovery.Letter.Restart.Symmetry.Spin := ⟨g.perm.symm,fun j => g.negative (g.perm.symm j)⟩
  have h (x : SpinSpace 2) : color s x = U x := by
    refine PiLp.ext fun i => ?_
    rw [hU x i]
    have h₁ := color_apply s x (g.perm i)
    have h₂ : s.perm (g.perm i) = i := g.perm.symm_apply_apply i
    have h₃ : s.sign (g.perm i) = if g.negative i then -1 else 1 :=
      congrArg (fun j => if g.negative j then (-1:ℝ) else 1) (g.perm.symm_apply_apply i)
    rw [h₂,h₃] at h₁
    refine h₁.trans ?_
    unfold Tag.Color.value
    split_ifs <;> ring
  refine ⟨(1,s),fun σ => ?_,fun b => ?_⟩
  · funext x
    refine Subtype.ext ?_
    change color s (σ (site (1:Space)⁻¹ x)).val = U (σ x).val
    rw [h,inv_one,map_one]
    rfl
  · funext j
    have h₁ : (g.perm.symm (g.perm j)) = j := g.perm.symm_apply_apply j
    change Signed.twist Bool.not (g.negative (g.perm.symm (g.perm j))) (b (g.perm j)) =
      if g.negative j then !(b (g.perm j)) else b (g.perm j)
    rw [h₁]
    rfl

variable {A : Type} [Fintype A] {φ : Group3 →* Equiv.Perm A}

theorem colored_of_covariant {V : Ω → A × Tag.Bits → ℝ}
    (hV : ∀ a σ b, V (turn a σ) (bits φ a b) = V σ b) : Gain.Private.Colored V := by
  intro g U hU σ b
  obtain ⟨a,ha,hb⟩ := turn_tag g hU
  refine Eq.symm (Fintype.sum_equiv (φ a) _ _ fun x => ?_)
  have h := hV a σ (x,b)
  rw [ha] at h
  have h₁ : bits φ a (x,b) = (φ a x,g.bits b) := Prod.ext rfl (hb b)
  rw [h₁] at h
  exact h.symm

/-- The uniform letter law. -/
def uniform (B : Type) [Fintype B] [Nonempty B] : Law B where
  mass _ := (Fintype.card B:ℝ)⁻¹
  positive _ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  total := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
