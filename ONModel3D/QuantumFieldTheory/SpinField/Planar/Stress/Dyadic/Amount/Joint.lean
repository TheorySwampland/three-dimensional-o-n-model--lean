module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Conditional

/-!
# Joint moment estimates on the Palm plan

Integrating the fixed-plan bounds gives moment control of the whole
mass in a single probability space. The intensity of the selected
color is left for the final Palm reconstruction.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open NonGaussian

variable (N : Nets) (W : Grid.Window) {ν μ : Grid.Law} {M : ℝ} {r : ℕ}

theorem changes_bound (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (p : Part) (b : Bool) (hr : 2 * N.reach ≤ r) (hM : ∀ b, N.depth b ≤ M) :
    ∀ u ∈ box r, ∃ C : ℝ, ∀ ω σ, |N.changes W ν p b ω u σ| ≤ C :=
  fun u _ => ⟨_,fun ω => (N.changes_uniform W hν hc p b hr hM ω u).pointwise⟩

theorem mass_moment (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (p : Part) (b : Bool) (hr : 2 * N.reach ≤ r) (hM : ∀ b, N.depth b ≤ M)
    (hμ : Grid.Input ν r μ) (ω : Sample) :
    let f := fun σ => mass r (N.changes W ν p b) (ω, σ)
    MemLp f 6 μ.toMeasure ∧ lpNorm f 6 μ.toMeasure ≤ jointPrice N.k W * M ^ 27 := by
  let X := N.changes W ν p b ω
  let Y := fun u σ => |X u σ|
  have h (u) := (N.changes_estimate W hν hc p b hr hM ω u).moment μ hμ
  have hy (u) : MemLp (Y u) 6 μ.toMeasure := by
    simpa only [Y,X,Real.norm_eq_abs] using! (h u).1.norm
  dsimp only
  rw [show (fun σ => mass r (N.changes W ν p b) (ω, σ)) = ∑ u ∈ box r, Y u by
    funext σ
    rw [Finset.sum_apply]
    rfl]
  refine ⟨memLp_finsetSum' _ (fun u _ => hy u),
    (lpNorm_sum_le (fun u _ => hy u) (by norm_num)).trans ?_⟩
  have hb (u) : lpNorm (Y u) 6 μ.toMeasure ≤ N.incidence ω b u *
      (2 * (rootPrice N.k W * M ^ 24)) := by
    unfold Y X
    rw [lpNorm_fun_abs (h u).1.aestronglyMeasurable]
    exact (h u).2
  refine (Finset.sum_le_sum (fun u _ => hb u)).trans ?_
  rw [← Finset.sum_mul]
  have hh := rootPrice_pos W N.k
  refine (mul_le_mul_of_nonneg_right (N.incidence_sum hc hM ω b (box r))
    (by positivity : 0 ≤ 2 * (rootPrice N.k W * M ^ 24))).trans_eq ?_
  unfold jointPrice
  ring

theorem joint_mass (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (p : Part) (b : Bool) (hr : 2 * N.reach ≤ r) (hM : ∀ b, N.depth b ≤ M)
    (hμ : Grid.Input ν r μ) :
    let Q := (N.palmLaw b).toMeasure.prod μ.toMeasure
    MemLp (mass r (N.changes W ν p b)) 6 Q ∧
      lpNorm (mass r (N.changes W ν p b)) 6 Q ≤ jointPrice N.k W * M ^ 27 := by
  have hp := jointPrice_pos W N.k
  have hm := (N.depth_one false).trans (hM false)
  have he : Measurable (mass r (N.changes W ν p b)) :=
    Finset.measurable_fun_sum _ fun u _ => (N.measurable_changes W ν p b u).abs
  simpa only [Nat.cast_ofNat] using! Grid.joint_moment (μ := μ)
    (π := (N.palmLaw b).toMeasure)
    (F := fun ω σ => mass r (N.changes W ν p b) (ω, σ))
    (by decide : 1 ≤ 6) (by positivity : 0 ≤ jointPrice N.k W * M ^ 27)
    he (fun ω => by
      simpa only [Nat.cast_ofNat] using! N.mass_moment W hν hc p b hr hM hμ ω)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
