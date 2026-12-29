module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior.Convergence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Finite.Atom
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Coupling.Convergence.Record
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior.Density
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Coupling.Chain
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Extension.Contraction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Approximating a square-integrable field observation by spin readings

At each mesh choose a spin reading near the infimum of the coupled
square error. For any fixed accuracy a single compact cylinder serves
as a competitor along the tail of the sequence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Boundary.Approximation

open Critical Filter MeasureTheory Scaling QFTInfra.Foundation
open Strong.Mesh (field)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {X : Field 2 → ℝ}

theorem exists_sequence (hS : IsRawField S)
    (_h : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hp : ∀ n, Measurable (π n)) (hl : ∀ n, ρ.map (π n) = ν.toMeasure)
    (hG : Measurable G) (hg : ρ.map G = μ.toMeasure)
    (ht : ∀ f : SpinTest 2, TendstoInMeasure ρ
      (fun n ξ => field S z (a n) (π n ξ) f) atTop (fun ξ => G ξ f))
    (hX : MemLp X 2 μ.toMeasure) :
    ∃ Z : ℕ → Ω → ℝ, (∀ n, MemLp (Z n) 2 ν.toMeasure) ∧
      Tendsto (fun n => ∫ ξ, (Z n (π n ξ) - X (G ξ))^2 ∂ρ) atTop (𝓝 0) := by
  let T := {w : Ω → ℝ // MemLp w 2 ν.toMeasure}
  let : Nonempty T := ⟨⟨fun _ => 0,memLp_const _⟩⟩
  let err (n : ℕ) (w : T) := ∫ ξ, (w.val (π n ξ) - X (G ξ))^2 ∂ρ
  have select (n : ℕ) : ∃ w : T, err n w < (⨅ v, err n v) + 1 / (n + 1 : ℝ) :=
    exists_lt_of_ciInf_lt (lt_add_of_pos_right _ (by positivity))
  choose Z hZ using select
  refine ⟨fun n => (Z n).val,fun n => (Z n).property,?_⟩
  have hm : MeasurePreserving G ρ μ.toMeasure := ⟨hG,hg⟩
  have hmπ (n) : MeasurePreserving (π n) ρ ν.toMeasure := ⟨hp n,hl n⟩
  let F (n : ℕ) := field S z (a n)
  have hF (n) : Measurable (F n) := (lattice_scaled hS z (a n)).1
  refine tendsto_order.mpr ⟨fun _ he => .of_forall fun _ =>
    he.trans_le (integral_nonneg fun _ => sq_nonneg _),?_⟩
  intro ε he
  have hd : 0 < ε/8 := by positivity
  have hx := hX.aestronglyMeasurable
  obtain ⟨Y,hY,hy⟩ := Strong.Exterior.dense μ
    (Block.Coupling.Convergence.observed hx.measurable_mk)
    ((memLp_congr_ae hx.ae_eq_mk).mp hX) hd
  have hy' : (∫ ω, (Y ω - X ω)^2 ∂μ.toMeasure) < ε/8 := by
    refine lt_of_eq_of_lt (integral_congr_ae ?_) hy
    filter_upwards [hx.ae_eq_mk] with ω hω
    rw [← hω,sub_sq_comm]
  have htY := hY.converges (F := fun n => F n ∘ π n) (fun n => (hF n).comp (hp n)) hG ht
  have ht' : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [htY.eventually_lt_const hd,ht'.eventually_lt_const hd] with n hn hn'
  let W : T := ⟨Y ∘ F n,(hY.memLp (ν.toMeasure.map (F n))).comp_measurePreserving
    (show MeasurePreserving (F n) ν.toMeasure _ from ⟨hF n,rfl⟩)⟩
  have hi := ciInf_le (f := err n) ⟨0,by
    rintro _ ⟨w,rfl⟩
    exact integral_nonneg fun _ => sq_nonneg _⟩ W
  have hyG := hY.memLp μ.toMeasure
  have hq := Strong.Coupling.chain (W.property.comp_measurePreserving (hmπ n))
    (hyG.comp_measurePreserving hm) (hX.comp_measurePreserving hm) (hX.comp_measurePreserving hm)
  simp only [Function.comp_apply,sub_self,zero_pow (by decide : 2 ≠ 0),
    integral_zero,add_zero] at hq hn
  rw [Strong.Extension.transport hm hyG hX] at hq
  refine (hZ n).trans ?_
  unfold err at hi
  dsimp only [W,Function.comp_apply] at hi hq
  linarith only [hi,hq,hy',hn,hn',he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Boundary.Approximation
