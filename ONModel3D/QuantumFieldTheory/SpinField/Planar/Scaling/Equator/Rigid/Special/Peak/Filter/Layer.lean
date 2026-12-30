module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Charge.Band
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Charge.Band
import Mathlib.Tactic.Linarith

/-! Spectral projections of the complex unit heat. Restricting scalars
to the reals gives local finiteness of the occupied energies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter

open Module.End Set
open Real (exp)
open Thermal.Dose.Transport.Physical (occupied_finite)
open Selection.Threshold (level)
open scoped InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : H →L[ℂ] H} {d e : ℝ} {x : H}

def layer (K : H →L[ℂ] H) (d : ℝ) : Submodule ℂ H :=
  eigenspace K.toLinearMap (exp (-d) : ℂ)

theorem mem_layer : x ∈ layer K d ↔ K x = (exp (-d) : ℂ) • x :=
  mem_eigenspace_iff

variable [CompleteSpace H]

theorem layer_finite (hc : IsCompactOperator K) (d : ℝ) : FiniteDimensional ℂ (layer K d) :=
  ContinuousLinearMap.finite_dimensional_eigenspace hc _ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')

local instance layer_complete (K : H →L[ℂ] H) (d : ℝ) : CompleteSpace (layer K d) :=
  (K.isClosed_eigenspace (exp (-d) : ℂ)).completeSpace_coe

def part (K : H →L[ℂ] H) (d : ℝ) : H →L[ℂ] H :=
  (layer K d).starProjection

theorem part_mem (K : H →L[ℂ] H) (d : ℝ) (x : H) : part K d x ∈ layer K d :=
  ((layer K d).orthogonalProjectionOnto x).property

theorem part_self (hx : x ∈ layer K d) : part K d x = x :=
  Submodule.starProjection_eq_self_iff.mpr hx

theorem part_norm (K : H →L[ℂ] H) (d : ℝ) (x : H) : ‖part K d x‖ ≤ ‖x‖ :=
  ((part K d).le_of_opNorm_le ((layer K d).starProjection_norm_le) x).trans_eq (one_mul _)

theorem part_other (hs : K.toLinearMap.IsSymmetric) (hx : x ∈ layer K d) (hne : e ≠ d) :
    part K e x = 0 := by
  apply ((layer K e).starProjection_apply_eq_zero_iff).mpr
  intro y hy
  have h : (exp (-e) : ℂ) ≠ (exp (-d) : ℂ) :=
    fun he => hne (neg_injective (Real.exp_injective (Complex.ofReal_injective he)))
  exact hs.orthogonalFamily_eigenspaces h ⟨y,hy⟩ ⟨x,hx⟩

structure Levels (K : H →L[ℂ] H) : Prop where
  compact : IsCompactOperator K
  symmetric : K.toLinearMap.IsSymmetric
  expansion : ∀ x, HasSum (fun d => part K d x) x

theorem Levels.pythagoras (h : Levels K) {f : ℝ → H} (hf : ∀ d, f d ∈ layer K d)
    (S : Finset ℝ) : ‖∑ d ∈ S, f d‖^2 = ∑ d ∈ S, ‖f d‖^2 := by
  have ho : OrthogonalFamily ℂ (fun d => layer K d) (fun d => (layer K d).subtypeₗᵢ) :=
    h.symmetric.orthogonalFamily_eigenspaces.comp (f := fun d : ℝ => (exp (-d) : ℂ))
      (fun _ _ he => neg_injective (Real.exp_injective (Complex.ofReal_injective he)))
  exact ho.norm_sum (fun d => ⟨f d,hf d⟩) S

theorem Levels.finite (h : Levels K) (D : ℝ) :
    {d : ℝ | d ≤ D ∧ layer K d ≠ ⊥}.Finite := by
  let T := K.restrictScalars ℝ
  have hs : T.toLinearMap.IsSymmetric := by
    intro x y
    change ⟪K x,y⟫_ℝ = ⟪x,K y⟫_ℝ
    rw [real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ]
    exact congrArg Complex.re (h.symmetric x y)
  have hc : IsCompactOperator T := h.compact
  refine (occupied_finite hs hc D).subset ?_
  rintro d ⟨hd,hm⟩
  obtain ⟨x,hx,hx'⟩ := (Submodule.ne_bot_iff _).mp hm
  refine ⟨hd,(Submodule.ne_bot_iff _).mpr ⟨x,?_,hx'⟩⟩
  exact mem_eigenspace_iff.mpr ((mem_layer.mp hx).trans (Complex.coe_smul _ _))

/-- The gap depends on this heat step, and can be selected before the reading. -/
theorem Levels.gap (h : Levels K) (D : ℝ) :
    ∃ p > D, ∀ d > D, layer K d ≠ ⊥ → p ≤ d := by
  classical
  let S := insert (D+1) ({d : ℝ | d ≤ D+1 ∧ layer K d ≠ ⊥} ∩ Ioi D)
  have hs : S.Finite := ((h.finite (D+1)).subset inter_subset_left).insert _
  have hn : hs.toFinset.Nonempty := ⟨D+1,hs.mem_toFinset.mpr (mem_insert ..)⟩
  let p := hs.toFinset.min' hn
  have hm : p ∈ S := hs.mem_toFinset.mp (Finset.min'_mem _ _)
  have hp (d : ℝ) (hd : d ∈ S) : p ≤ d := Finset.min'_le _ _ (hs.mem_toFinset.mpr hd)
  refine ⟨p,?_,fun d hd hv => ?_⟩
  · rcases mem_insert_iff.mp hm with he | he
    · exact he.symm ▸ lt_add_one D
    exact he.2
  rcases le_total (D+1) d with he | he
  · exact (hp _ (mem_insert ..)).trans he
  exact hp d (mem_insert_of_mem _ ⟨⟨he,hv⟩,hd⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter
end
