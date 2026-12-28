module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Extend.Setting

/-! Finite sums of observations with converging conditional
projections have the same convergence property. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Extend

open Critical MeasureTheory Filter QFTInfra.Foundation
open Strong.Magnetic (info info_le)
open Strong.Exterior (Cylinder)
open Cell (read Row)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
variable {s : Setting ρ} {X Y : Field 2 → ℝ} {b c : ℕ → Cut} {j : ℕ}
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Extend
end
