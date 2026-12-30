module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short.Price
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Sample

/-! The residual unit transfer leaves the Gram limit unchanged.
Both sides of each matrix entry may use the moving normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Network
open Equator.Rigid (axialUnit)
open Network.Eliminate (Label sampleMesh low pointVector realize)
open Network.Eliminate.Wall (Test Outer row channel)
open scoped Topology Ring
open Finset Network.Eliminate.Sample
open Uniqueness.Rank.Radial.Wall.Read (space)
open Uniqueness.Rank.Radial.Projection (combine)
open InnerProductSpace (rankOne)
open Stress.Insertion.Radial (inner_vector)
open Letter.Packet.Field.Radial (System)
open scoped InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {a : ℕ → Spacing} {Δ : ℝ}
    {u₁ v₁ u₂ v₂ R : ℝ} {κ : Type} [Fintype κ]
    {r : ℕ → ℕ} {z : ℕ → Spacing}

theorem pair (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : Vanishing a) (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (a i)) atTop (𝓝 Q))
    (s : System Q Δ) (hr : Tendsto (fun n => (a n).val * (r n : ℝ)) atTop (𝓝 R))
    (hb : v₁ < R) (hz : Tendsto (fun i => (z i).val) atTop (𝓝 1))
    (c : Label u₁ v₁ →₀ ℝ) (d : Label u₂ v₂ →₀ ℝ) :
    Tendsto (fun n => ∫ σ, (outer hν (a n) Δ (weighted (z n) d)).val σ *
        (inner hν (a n) (r n) (weighted (z n) c)).val σ ∂ν.toMeasure) atTop
      (𝓝 ⟪combine (pointVector Q Δ) d, combine (pointVector Q Δ) c⟫_ℝ) := by
  have h := tendsto_finsetSum (univ : Finset d.support) fun v _ =>
    tendsto_finsetSum (univ : Finset c.support) fun w _ =>
      ((weighted_limit hz d v.val).mul (weighted_limit hz c w.val)).mul
        (word_limit hν (Δ := Δ) hS hp ha hl hr hb v.val.val w.val)
  have he := tendsto_finsetSum (univ : Finset d.support) fun v _ =>
    tendsto_finsetSum (univ : Finset c.support) fun w _ =>
      (word_limit hν (Δ := Δ) hS hp ha hl hr hb v.val.val w.val).const_mul (d v.val * c w.val)
  have he' := he.congr fun n => (integral_pair hν (a n) (r n) Δ c d).symm
  rw [← tendsto_nhds_unique he' (pair_limit hν hS hp ha hl s hr hb c d)]
  exact h.congr fun n =>
    (integral_pair hν (a n) (r n) Δ (weighted (z n) c) (weighted (z n) d)).symm

variable {W : Submodule ℝ (space Q Δ)} [FiniteDimensional ℝ W]

theorem operator (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : Vanishing a) (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (a i)) atTop (𝓝 Q))
    (s : System Q Δ) (hr : Tendsto (fun n => (a n).val * (r n : ℝ)) atTop (𝓝 R))
    (hb : v₁ < R) (hz : Tendsto (fun i => (z i).val) atTop (𝓝 1))
    (e : OrthonormalBasis κ ℝ W) (c : κ → Label u₁ v₁ →₀ ℝ) (d : κ → Label u₂ v₂ →₀ ℝ) :
    Tendsto (fun n => channel e ν (fun j => inner hν (a n) (r n) (weighted (z n) (c j)))
        (fun i => outer hν (a n) Δ (weighted (z n) (d i)))) atTop
      (𝓝 ((realize e d Q Δ).adjoint.comp (realize e c Q Δ))) := by
  let C (n : ℕ) := channel e ν (fun j => inner hν (a n) (r n) (weighted (z n) (c j)))
    (fun i => outer hν (a n) Δ (weighted (z n) (d i)))
  let T := (realize e d Q Δ).adjoint.comp (realize e c Q Δ)
  have he (i j : κ) : Tendsto (fun n => ⟪e i,C n (e j)⟫_ℝ) atTop (𝓝 ⟪e i,T (e j)⟫_ℝ) := by
    simp only [C,Eliminate.Wall.channel_entry,T,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right,realize_basis e]
    exact pair hν hS hp ha hl s hr hb hz (c j) (d i)
  have ht := tendsto_finsetSum univ fun j (_ : j ∈ (univ : Finset κ)) =>
    tendsto_finsetSum (univ : Finset κ) fun i _ => (he i j).smul_const (rankOne ℝ (e i) (e j))
  change Tendsto C atTop (𝓝 T)
  rw [operator_eq e T]
  exact ht.congr fun n => (operator_eq e (C n)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short
end
