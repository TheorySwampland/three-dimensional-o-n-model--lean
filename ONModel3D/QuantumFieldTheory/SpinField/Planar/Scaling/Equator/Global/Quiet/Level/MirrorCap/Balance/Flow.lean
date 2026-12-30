module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Balance.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Perturb.Value
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Motion
import Mathlib.Tactic.Ring

/-! On the amplified vector, only the upper-left entry moves along
the modular orbit. The off-diagonal vacuum entries stay fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Balance

open Filter MeasureTheory Set
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open Relative (Slot Regular)
open scoped Topology InnerProductSpace Real

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (S : Slot H K) {M : VonNeumannAlgebra H} {x Ω : H} {a b s : ℝ}

def across := S.left 0 1 1 + S.left 1 0 1

def exchange := S.right 0 1 1 + S.right 1 0 1

theorem across_mem (M : VonNeumannAlgebra H) : across S ∈ S.rows M :=
  add_mem (S.left_mem (one_mem _) _ _) (S.left_mem (one_mem _) _ _)

theorem exchange_mem (M : VonNeumannAlgebra H) : exchange S ∈ (S.rows M).commutant :=
  add_mem (S.right_mem (one_mem _) _ _) (S.right_mem (one_mem _) _ _)

theorem across_pair (Ω : H) : across S (S.pair Ω Ω) = off S Ω := by
  simp [across,off,S.left_pair]

theorem exchange_pair (Ω : H) : exchange S (S.pair Ω Ω) = off S Ω := by
  simp [exchange,off,S.right_pair,add_comm]

theorem fixed (h : StandardAt M Ω) (t : ℝ) :
    S.flow (diagonal h) t (off S Ω) = off S Ω := by
  rw [← across_pair]
  refine S.fixed (diagonal h) (across_mem S M) (exchange_mem S M) ?_ ?_ ?_ t
  · rw [IsSelfAdjoint,across,star_add,S.star_left,S.star_left,star_one,add_comm]
  · rw [IsSelfAdjoint,exchange,star_add,S.star_right,S.star_right,star_one,add_comm]
  · rw [across_pair,exchange_pair]

theorem same_space (h : StandardAt M Ω) (x : H) (hs : 0 < s) :
    standard (regular S h x hs).last (regular S h x hs).last' = S.space (diagonal h) := by
  refine StandardSubspace.ext ?_
  exact scaled_space (S.rows M) (S.pair Ω Ω) unit_pos.ne'

theorem orbit (h : StandardAt M Ω) (x : H) (hs : 0 < s) (t : ℝ) :
    motion (standard (regular S h x hs).last (regular S h x hs).last') t (sample S x Ω s) =
      scale s • (S.put 0 0 (motion (standard h.1 h.2) t x) + s • off S Ω) := by
  rw [same_space S h x hs]
  let F := S.flow (diagonal h) t
  have lin (u : ℝ) (y : K) : F (u • y) = u • F y := by
    rw [← Complex.coe_smul,map_smul,Complex.coe_smul]
  change S.flow (diagonal h) t (sample S x Ω s) = _
  rw [sample,mixed,lin,map_add,lin,fixed S h,S.flow_put,S.part_zero]

theorem lifted_deriv (h : StandardAt M Ω) (hs : 0 < s) {D : H} {d : ℝ}
    (hd : HasDerivAt (fun t => motion (standard h.1 h.2) t x) D 0)
    (he : ⟪x,D⟫_ℂ = Complex.I * d) :
    let r := regular S h x hs
    ∃ v, HasDerivAt (fun t => motion (standard r.last r.last') t (sample S x Ω s)) v 0 ∧
      ⟪sample S x Ω s,v⟫_ℂ = Complex.I * ((scale s)^2 * d : ℝ) := by
  refine ⟨scale s • S.put 0 0 D,?_,?_⟩
  · simp_rw [orbit S h x hs]
    have h₁ := ((S.put 0 0).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
    exact (h₁.add_const (s • off S Ω)).const_smul (scale s)
  · have hz : ⟪off S Ω,S.put 0 0 D⟫_ℂ = 0 := by simp [off,S.put_inner]
    rw [sample,mixed,inner_smul_left_eq_smul,inner_smul_right_eq_smul,inner_add_left,
      inner_smul_left_eq_smul,hz,smul_zero,add_zero,S.put_inner,ite_eq_left ⟨rfl,rfl⟩,he]
    simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Balance
