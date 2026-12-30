module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Germ

/-! The unit table leaves only the two heat factors. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element

open Filter MeasureTheory NonGaussian StatisticalMechanics
open Axis.Purity.Insert (Grid physicalLimit Plays step_pow limit_unique heat_limit limit_heat)
open Equator.Loop.Time.Light.Plane (nested_le Whole step count)
open Equator.Loop.Time.Light.Ultra (inner_vector)

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    (g : Grid hν U t) (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)

local notation "κ" => (fun a : ℝ => Equator.Loop.Time.Light.Plane.time hν (nested_le U hW) g.tends ((a:ℂ)*Complex.I))

private theorem row_unit (a b : ℝ) (i : ℕ) :
    g.row g.cell 1 a b i = step hν ^ count t a i * step hν ^ count t b i := by
  have he (σ) : g.read g.cell 1 i σ = 1 := map_one _
  have hd : DependsOn (g.read g.cell 1 i) {u : Site | |u 0| ≤ ((0:ℕ):ℤ)} :=
    by intro x y _; exact (he x).trans (he y).symm
  rw [Grid.row, step_pow, step_pow, ← pow_add]
  exact (Plays.sandwich hν (g.bounded g.cell 1 i) hd (Nat.zero_le _) (Nat.zero_le _)).unique
    ((Plays.forward hν _).congr (funext fun σ => by rw [he, Complex.ofReal_one]))

theorem op_unit {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    g.op hW g.cell 1 a b = κ (a+b) := by
  let S := fun _ : ℕ => (1 : Whole ν →L[ℂ] Whole ν)
  have hS : Axis.Purity.Insert.Tame U S := ⟨‖(1 : Whole ν →L[ℂ] Whole ν)‖, .of_forall fun _ => le_rfl⟩
  have h₀ : physicalLimit hν hW g.tends S = 1 := by
    refine limit_unique hν hW g.tends hS fun x y ξ η hx hy => ?_
    have h := inner_vector U ξ η
    rw [hx, hy, LinearIsometry.inner_map_map] at h
    exact h
  have h₁ := heat_limit hν hW g.tends hS ha
  simp only [h₀, S, mul_one] at h₁
  have h₂ : Axis.Purity.Insert.Tame U (fun i => step hν ^ count t a i) := by
    refine ⟨1, .of_forall fun i => ?_⟩
    exact Equator.Loop.Time.Light.Energy.contract_pow (Equator.Loop.Time.Light.Plane.step_norm hν) _
  rw [Grid.op, funext (row_unit g a b), limit_heat hν hW g.tends h₂ hb, h₁]
  exact ((plane_clock hν hW g.tends).add a b ha.le hb.le).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element
