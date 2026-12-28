module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.WeightedMoment

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Definition

/-! # Uniform moments at a translated lattice cell -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open Mesh.Grid
open scoped ENNReal

open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

variable {ν μ : Law} {I Ω : Type} [Fintype I] [MeasurableSpace Ω]

theorem centered_translate (hν : IsFreeBoundaryState betaChi ν)
    (M : ℝ) (w : Weight I) (T : Table I) (u : Site) (σ : SpinConfiguration 2) :
    centered ν (root ν M w T) (moveSpin u σ) = centered ν (root ν M w (T.translate u)) σ := by
  have hw : Transforms (T.translate u) M (Equiv.refl _) (fun _ => 1) 1 w w := by
    intro n _ _ i _ b
    simp only [Finset.prod_const_one, one_mul]
    rfl
  simpa only [one_mul] using! centered_transform (matches_translate T u)
    (Posterior.shift_preserving hν u) hw σ

theorem raw_translate (hν : IsFreeBoundaryState betaChi ν)
    (ℓ M K : ℝ) (π : ProbabilityMeasure Ω) (D : Ω → Table I)
    (V : Ω → Weight I) (u : Site) (σ : SpinConfiguration 2) :
    raw ν ℓ M K π D V (moveSpin u σ) =
      raw ν ℓ M K π (fun ω => (D ω).translate u) V σ := by
  simp only [raw, centered_translate hν]

def netPrice (W : Window) (k p : ℕ) : ℝ :=
  momentPrice (Signal.rate (Net.variancePrice W k)) (max 2 (Net.variancePrice W k))
    (Net.capacity k) p

theorem netPrice_pos (W : Window) (k p : ℕ) : 0 < netPrice W k p :=
  momentPrice_pos (Signal.rate_pos _)
    ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _))
    (Net.capacity_pos _) _

theorem raw_translate_lp (hν : IsFreeBoundaryState betaChi ν)
    (W : Window) (H : Marks) {k p s : ℕ} {ℓ M L : ℝ}
    {V : Net.Public H → Weight (Net.Index k M)} {u : Site}
    (hk : 4 ≤ (k : ℝ)) (hℓ : 4 ≤ ℓ) (hM : 1 ≤ M) (hL : 0 ≤ L)
    (hw : ∀ ω, Bounded (Net.table W ν H k ℓ M ω) M L (V ω))
    (hm : ∀ n i b, Measurable fun ω => V ω n i b)
    (hp : 1 ≤ p) (hu : u ∈ box s) (hμ : Input ν (Net.reach ℓ M + s) μ) :
    let F := raw ν ℓ M ((k : ℝ)^3) (Net.law H) (Net.table W ν H k ℓ M) V
    MemLp (fun σ => F (moveSpin u σ)) p μ.toMeasure ∧
      lpNorm (fun σ => F (moveSpin u σ)) p μ.toMeasure ≤
        (k : ℝ)^3 * ℓ⁻¹ ^ 3 * (L / 4096 * netPrice W k p * M ^ 24) := by
  simp only [raw_translate hν]
  exact raw_lp (Net.law H) ((Net.measurable_table W ν H k ℓ M).translate u)
    (Net.regular_translate W H hν hk hℓ hM hu) (Signal.rate_pos _)
    ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)) hM hL
    (fun ω => hw ω) hm hp hμ (Net.channels (by linarith : 1 ≤ (k : ℝ)) hM)
    (by positivity) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
