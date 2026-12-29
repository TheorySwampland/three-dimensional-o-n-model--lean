module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Sample.Word
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Ring

/-! The actual lattice column and the reflected row converge together
in their finite cross Gram channel. Each summand is a separated axial
moment and the finite rank-one expansion gives operator norm convergence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Sample

open Critical Filter MeasureTheory NonGaussian Stress Stress.Fixed
open Stress.Insertion.Radial (inner_vector)
open Equator.Rigid (normalizedKernel)
open Letter.Packet.Field.Radial (System)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Uniqueness.Rank.Radial.Projection (combine)
open InnerProductSpace (rankOne rankOne_apply)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    {a₁ b₁ a₂ b₂ : ℝ}

private theorem integral_pair (a : Spacing) (r : ℕ) (Δ : ℝ)
    (c : Label a₁ b₁ →₀ ℝ) (d : Label a₂ b₂ →₀ ℝ) :
    (∫ σ, (outer hν a Δ d).val σ * (inner hν a r c).val σ ∂ν.toMeasure) =
      ∑ v : d.support, ∑ w : c.support, d v.val * c w.val *
        ∫ σ, (outerWord hν a Δ v.val.val).val σ *
          (innerWord hν a r w.val.val).val σ ∂ν.toMeasure := by
  let P (v : d.support) (w : c.support) (σ : SpinConfiguration 2) :=
    (outerWord hν a Δ v.val.val).val σ * (innerWord hν a r w.val.val).val σ
  have hi (v : d.support) (w : c.support) : Integrable (P v w) ν.toMeasure :=
    ((outerWord hν a Δ v.val.val).property.mul
      (innerWord hν a r w.val.val).property.1).integrable ν
  have hterm (v : d.support) (w : c.support) :
      Integrable (fun σ => d v.val * c w.val * P v w σ) ν.toMeasure :=
    (hi v w).const_mul _
  have he (σ : SpinConfiguration 2) :
      (outer hν a Δ d).val σ * (inner hν a r c).val σ =
        ∑ v : d.support, ∑ w : c.support, d v.val * c w.val * P v w σ := by
    simp only [outer_apply, inner_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by unfold P; ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun v _ => integrable_finsetSum _ fun w _ => hterm v w)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [integral_finsetSum _ (fun w _ => hterm v w)]
  simp only [integral_const_mul, P]

private theorem combine_eq {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : ι → E) (c : ι →₀ ℝ) :
    combine u c = ∑ i : c.support, c i.val • u i.val := by
  rw [combine, Finsupp.sum, ← Finset.sum_attach c.support, Finset.univ_eq_attach]

variable {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {Δ R : ℝ}
    {a : ℕ → Spacing} {r : ℕ → ℕ}
    (hS : IsRawField S) (hp : p ≠ 0) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (s : System Q Δ)
    (hr : Tendsto (fun n => (a n).val * (r n : ℝ)) atTop (𝓝 R)) (hb : b₁ < R)

include hν hS hp ha hl s hr hb in
theorem pair_limit (c : Label a₁ b₁ →₀ ℝ) (d : Label a₂ b₂ →₀ ℝ) :
    Tendsto (fun n => ∫ σ, (outer hν (a n) Δ d).val σ *
        (inner hν (a n) (r n) c).val σ ∂ν.toMeasure) atTop
      (𝓝 ⟪combine (pointVector Q Δ) d, combine (pointVector Q Δ) c⟫_ℝ) := by
  have hl' := tendsto_finsetSum Finset.univ fun v (_ : v ∈ (Finset.univ : Finset d.support)) =>
    tendsto_finsetSum (Finset.univ : Finset c.support) fun w _ =>
      (word_limit hν (Δ := Δ) hS hp ha hl hr hb v.val.val w.val).const_mul (d v.val * c w.val)
  have he :
      ⟪combine (pointVector Q Δ) d, combine (pointVector Q Δ) c⟫_ℝ =
        ∑ v : d.support, ∑ w : c.support, d v.val * c w.val *
          Stress.Insertion.Radial.pairing (magneticExtension (normalizedKernel Q)) Δ
            v.val.val w.val.val := by
    rw [combine_eq, combine_eq, sum_inner]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, pointVector, pointVector,
      inner_vector s.geometry.conformal]
    ring
  rw [he]
  exact hl'.congr fun n => (integral_pair hν (a n) (r n) Δ c d).symm

variable {W : Submodule ℝ (space Q Δ)} [FiniteDimensional ℝ W]
    {κ : Type} [Fintype κ] (e : OrthonormalBasis κ ℝ W)

omit [FiniteDimensional ℝ W] in
private theorem operator_eq (T : W →L[ℝ] W) :
    T = ∑ j, ∑ i, ⟪e i, T (e j)⟫_ℝ • rankOne ℝ (e i) (e j) := by
  refine ContinuousLinearMap.ext fun x => ?_
  calc
    T x = ∑ j, ⟪e j, x⟫_ℝ • T (e j) := by
      nth_rw 1 [← e.sum_repr' x]
      simp only [map_sum, map_smul]
    _ = (∑ j, ∑ i, ⟪e i, T (e j)⟫_ℝ • rankOne ℝ (e i) (e j)) x := by
      simp only [sum_apply, smul_apply, rankOne_apply, smul_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      nth_rw 1 [← e.sum_repr' (T (e j))]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, mul_comm]

omit [FiniteDimensional ℝ W] in
private theorem realize_basis (c : κ → Label a₁ b₁ →₀ ℝ) (i : κ) :
    realize e c Q Δ (e i) = combine (pointVector Q Δ) (c i) := by
  classical
  rw [realize_apply]
  simp only [e.inner_eq_ite, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

include hν hS hp ha hl s hr hb in
theorem channel_limit (c : κ → Label a₁ b₁ →₀ ℝ) (d : κ → Label a₂ b₂ →₀ ℝ) :
    Tendsto (fun n => Wall.channel e ν (fun j => inner hν (a n) (r n) (c j))
        (fun i => outer hν (a n) Δ (d i))) atTop
      (𝓝 ((realize e d Q Δ).adjoint.comp (realize e c Q Δ))) := by
  let C (n : ℕ) := Wall.channel e ν (fun j => inner hν (a n) (r n) (c j))
    (fun i => outer hν (a n) Δ (d i))
  let T := (realize e d Q Δ).adjoint.comp (realize e c Q Δ)
  change Tendsto C atTop (𝓝 T)
  have he (i j : κ) : Tendsto (fun n => ⟪e i,C n (e j)⟫_ℝ) atTop (𝓝 ⟪e i,T (e j)⟫_ℝ) := by
    simp only [C, Wall.channel_entry, T, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, realize_basis e]
    exact pair_limit hν hS hp ha hl s hr hb (c j) (d i)
  have ht := tendsto_finsetSum Finset.univ fun j (_ : j ∈ (Finset.univ : Finset κ)) =>
    tendsto_finsetSum (Finset.univ : Finset κ) fun i _ => (he i j).smul_const (rankOne ℝ (e i) (e j))
  rw [operator_eq e T]
  exact ht.congr fun n => (operator_eq e (C n)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Sample
end
