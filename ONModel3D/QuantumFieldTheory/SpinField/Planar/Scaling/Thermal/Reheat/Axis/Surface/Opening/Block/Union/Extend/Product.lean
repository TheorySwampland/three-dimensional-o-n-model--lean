module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Union.Extend.Setting
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-! Products with a bounded interior factor, then finite sums, preserve
convergence before and after conditioning. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Union.Extend

open Planar.Recovery
open Recovery.Block.Union.Extend (Match sum)
open Critical MeasureTheory Filter QFTInfra.Foundation
open Strong.Magnetic (info info_le)
open Strong.Exterior (Cylinder)
open Cell (read Row)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
variable {s : Setting ρ} {X Y : Field 2 → ℝ} {b c : ℕ → Cut} {j : ℕ}

private theorem product_mem {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {f g : E → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (hg : MemLp g 2 μ) :
    MemLp (f * g) 2 μ := by
  refine hg.norm.mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (.of_forall fun x => ?_)
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact hb x)

private theorem estimate (h : Known s Y) {C : ℝ} (hy : ∀ ω, |Y ω| ≤ C) :
    ∀ᵐ ξ ∂ρ, |(s.μ.toMeasure[Y | info s.U]) (s.G ξ)| ≤ C := by
  have hu : (fun ω => ‖Y ω‖) ≤ᵐ[s.μ.toMeasure] (fun _ => C) :=
    .of_forall fun ω => (Real.norm_eq_abs _).trans_le (hy ω)
  have hc := condExp_mono (m := info s.U) (h.final.integrable one_le_two).norm
    (integrable_const C) hu
  rw [condExp_const (info_le s.U)] at hc
  have he := (norm_condExp_le Y).trans hc
  filter_upwards [s.limit.quasiMeasurePreserving.ae he] with ξ hξ
  exact (Real.norm_eq_abs _).symm.trans_le hξ

/-- Pulling out one readable factor commutes with the two projections
once its finite list of interior probes is present. -/
theorem Known.product (h : Known s Y) {C : ℝ} (hy : ∀ ω, |Y ω| ≤ C)
    (hm : Measurable[info s.U] X) (hb : ∀ ω, |X ω| ≤ 1)
    (hl : ∀ᶠ n in atTop, Measurable[s.m n] (X ∘ s.F n))
    (hx : Match ρ (fun n ξ => X (s.F n (s.π n ξ))) (fun ξ => X (s.G ξ))) :
    Known s (X * Y) := by
  have hm' := hm.mono (info_le s.U) le_rfl
  have hp (n) : MemLp (X ∘ s.F n) 2 (s.ν n).toMeasure :=
    MemLp.of_bound (hm'.comp (s.measured n)).aestronglyMeasurable 1
      (.of_forall fun _ => (Real.norm_eq_abs _).trans_le (hb _))
  have hq : MemLp X 2 s.μ.toMeasure :=
    MemLp.of_bound hm'.aestronglyMeasurable 1
      (.of_forall fun _ => (Real.norm_eq_abs _).trans_le (hb _))
  have hi (n) : MemLp ((X * Y) ∘ s.F n) 2 (s.ν n).toMeasure :=
    product_mem (hm'.comp (s.measured n)) (fun _ => hb _) (h.initial n)
  have hj := product_mem hm' hb h.final
  have h₁ n := (hp n).comp_measurePreserving (s.law n)
  have h₂ := hq.comp_measurePreserving s.limit
  refine ⟨hi, hj, hx.mul h.direct h₁ h₂
    (fun n => (h.initial n).comp_measurePreserving (s.law n))
    (h.final.comp_measurePreserving s.limit) (fun _ _ => hb _)
    (.of_forall fun _ => hy _), ?_⟩
  have he := hx.mul h.projected h₁ h₂
    (fun n => ((h.initial n).condExp (m := s.m n) one_le_two).comp_measurePreserving (s.law n))
    ((h.final.condExp (m := info s.U) one_le_two).comp_measurePreserving s.limit)
    (fun _ _ => hb _) (estimate h hy)
  refine he.congr ?_ ?_
  · filter_upwards [hl] with n hn
    exact (s.law n).quasiMeasurePreserving.ae
      (condExp_mul_of_stronglyMeasurable_left hn.stronglyMeasurable
        ((hi n).integrable one_le_two) ((h.initial n).integrable one_le_two)).symm
  exact s.limit.quasiMeasurePreserving.ae
    (condExp_mul_of_stronglyMeasurable_left hm.stronglyMeasurable
      (hj.integrable one_le_two) (h.final.integrable one_le_two)).symm

variable {J : Type} [Fintype J]

private theorem pull_sum {Δ : Type*} [mΔ : MeasurableSpace Δ] {ν : Measure Δ} [IsFiniteMeasure ν] {π : Ξ → Δ}
    (hp : MeasurePreserving π ρ ν) (m : MeasurableSpace Δ)
    {Y : J → Δ → ℝ} (hy : ∀ j, MemLp (Y j) 2 ν) :
    (fun ξ => ∑ j, (ν[Y j | m]) (π ξ)) =ᵐ[ρ]
      (fun ξ => (ν[(fun x => ∑ j, Y j x) | m]) (π ξ)) := by
  let _ : MeasurableSpace Δ := mΔ
  have he : (∑ j, Y j) = fun x => ∑ j, Y j x := by
    funext x
    exact Finset.sum_apply ..
  have h := condExp_finsetSum (s := Finset.univ) (fun j _ => (hy j).integrable one_le_two) m
  rw [he] at h
  filter_upwards [hp.quasiMeasurePreserving.ae h] with ξ hξ
  rw [hξ, Finset.sum_apply]

theorem known_sum {Y : J → Field 2 → ℝ} (h : ∀ j, Known s (Y j)) :
    Known s (fun ω => ∑ j, Y j ω) where
  initial n := memLp_finsetSum _ (fun j _ => (h j).initial n)
  final := memLp_finsetSum _ (fun j _ => (h j).final)
  direct := sum (fun j n => ((h j).initial n).comp_measurePreserving (s.law n))
    (fun j => (h j).final.comp_measurePreserving s.limit) (fun j => (h j).direct)
  projected := by
    have ht := sum
      (fun j n => (((h j).initial n).condExp (m := s.m n) one_le_two).comp_measurePreserving
        (s.law n))
      (fun j => ((h j).final.condExp (m := info s.U) one_le_two).comp_measurePreserving s.limit)
      (fun j => (h j).projected)
    exact ht.congr (.of_forall fun n =>
      pull_sum (s.law n) (s.m n) (fun j => (h j).initial n))
      (pull_sum s.limit (info s.U) (fun j => (h j).final))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Union.Extend
