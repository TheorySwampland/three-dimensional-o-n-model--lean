module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Freeze
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The wall estimate pays its uniform price before choosing
the lattice threshold on a fixed physical mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Grid
open Selection.Observation.Estimate.Discrete
open Selection.Observation.Estimate.Discrete.Change
open Displacement
open scoped Topology

variable {ν : Grid.Law} {k n L : ℕ} {W : Grid.Window} {Y : Grid.Marks}
    {A C γ c H p α κ ρ t v ε δ G T τ : ℝ}

theorem freeze_zero (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (hp : Parameters α κ)
    (hU : Uniform ν (Net.reading W ν Y k) A C γ c H p)
    (hr : VaryRoot ν (Net.reading W ν Y k) α κ A C γ c H p)
    (hρ : 0 < ρ) (hu : ρ ≤ 1) {ι : Type*} {l : Filter ι} {N : ι → ℕ}
    (hn : Tendsto N l atTop) (j : Fin 3)
    (hz : ∀ d : ℝ, 0 < d → ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ i in l,
      let n := N i
      let U := Net.reading W ν Y k
      (n:ℝ)^4 * Shell.mirror ν (divergence (U ((n:ℝ)*ε) (depth A ε)) j) ⌊ρ/2*n⌋₊ < d) :
    Tendsto (fun i =>
      let n := N i
      let U := Net.reading W ν Y k
      (n:ℝ)^4 * Shell.mirror ν (divergence (reading U (reportScale α κ) A n) j) ⌊ρ*n⌋₊)
      l (𝓝 0) := by
  obtain ⟨δ,B,hδ,_,h⟩ := freeze hν hk hA hp hU hr hρ hu
  have hb := (Response.Coarse.tendsto_spacing.rpow_const (Or.inr hδ.le)).const_mul B
  rw [Real.zero_rpow hδ.ne',mul_zero] at hb
  refine Metric.tendsto_nhds.mpr fun d hd => ?_
  obtain ⟨ε,he,hs,hz'⟩ := (h.and ((hb.eventually_lt_const (half_pos hd)).and
    (hz _ (half_pos hd)))).exists
  filter_upwards [hn.eventually he,hz'] with i hi hi'
  simp only [Real.dist_eq,sub_zero,abs_of_nonneg
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Shell.mirror_nonneg ..))]
  exact (hi j).trans_lt ((add_lt_add hs hi').trans_eq (add_halves _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair
end
