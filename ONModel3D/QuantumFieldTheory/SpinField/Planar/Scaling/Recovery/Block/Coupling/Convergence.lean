module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Coupling.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Coupling.Convergence.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Coupling.Convergence.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Lattice
import Mathlib.Tactic.Linarith

/-! Choose a finite record with small limiting prediction error.
For this fixed record both the lattice error and the probability
of a mismatch are controlled along the given sequence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Coupling

open Critical Filter MeasureTheory Scaling QFTInfra.Foundation
open Strong.Mesh (field)
open Cell (read)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {ν : ProbabilityMeasure Ω}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    {b : ℕ → Cut}

theorem convergence (hS : IsRawField S)
    (h : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hb : Generates Set.univ μ b)
    (hp : ∀ n, Measurable (π n)) (hl : ∀ n, ρ.map (π n) = ν.toMeasure)
    (hG : Measurable G) (hg : ρ.map G = μ.toMeasure)
    (hr : ∀ j : ℕ, Tendsto (fun n => ρ.real {ξ |
      read b j (G ξ) ≠ read b j (field S z (a n) (π n ξ))}) atTop (𝓝 0))
    (f : SpinTest 2) :
    TendstoInMeasure ρ (fun n ξ => field S z (a n) (π n ξ) f) atTop (fun ξ => G ξ f) := by
  let F (n : ℕ) := field S z (a n) ∘ π n
  have hF (n) : Measurable (F n) :=
    (show Measurable (field S z (a n)) from (lattice_scaled hS z (a n)).1).comp (hp n)
  refine angle hF hG (fun Y hy hY => ?_) f
  refine tendsto_order.mpr ⟨fun _ he => .of_forall fun _ =>
    he.trans_le (integral_nonneg fun _ => abs_nonneg _),?_⟩
  intro ε he
  have he' : 0 < ε / 3 := by linarith
  obtain ⟨j,hj⟩ := ((Convergence.limit hb hy.measurable hY).eventually_lt_const he').exists
  have ht := (Convergence.lattice hS h hb hp hl hy hY j).eventually_lt_const hj
  have hs := integral_map (μ := ρ) hG.aemeasurable
    (Convergence.measurable_error μ b hy.measurable j).aestronglyMeasurable
  rw [hg] at hs
  filter_upwards [ht,(hr j).eventually_lt_const he'] with n hn hn'
  refine (Convergence.compare μ b (hF n) hG hy.measurable hY j).trans_lt ?_
  rw [← hs]
  unfold F
  simp only [Function.comp_apply]
  linarith only [hn,hn',hj]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Coupling
