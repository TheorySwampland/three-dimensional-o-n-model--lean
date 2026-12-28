module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Trial

/-!
# Slowly increasing template widths on an arbitrary vanishing mesh

Each row may carry additional finite requirements. After a row has
been selected they continue to hold on every sufficiently fine mesh.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Critical.Interaction hiding radius
open Construction QFTInfra.CFT QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ B ε : ℝ} {μ : FieldLaw 2} {S : Scaling.LatticeFamily}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

namespace Visitor


variable {a : ℕ → Spacing} {t : ℝ}

/-- An integer width at fixed physical half-width, extended positively. -/
def width (t : ℝ) (b : Spacing) : ℕ+ :=
  ⟨max 1 ⌊t * b.val⁻¹⌋₊, Nat.zero_lt_one.trans_le (le_max_left _ _)⟩

theorem width_tendsto (ha : Vanishing a) (ht : 0 < t) :
    Tendsto (fun k => width t (a k)) atTop atTop := by
  refine tendsto_atTop.mpr fun N => ?_
  filter_upwards [(floor_radius ha ht).1.eventually_ge_atTop N.val] with k hk
  exact hk.trans (le_max_right _ _)

theorem spread_tendsto (ha : Vanishing a) (ht : 0 < t) :
    Tendsto (fun k => (Gap.spread (a k) (width t (a k))).val) atTop (𝓝 t) := by
  refine (floor_radius ha ht).2.congr' ?_
  filter_upwards [(floor_radius ha ht).1.eventually_ge_atTop 1] with k hk
  change (a k).val * (⌊t * (a k).val⁻¹⌋₊ : ℝ) =
    (a k).val * ((max 1 ⌊t * (a k).val⁻¹⌋₊ : ℕ) : ℝ)
  rw [max_eq_right hk]

/-- A requirement that can be met at any sufficiently small fixed
physical width and then any sufficiently fine mesh. -/
def Compatible (a : ℕ → Spacing) (P : ℕ → ℕ → ℕ+ → Prop) : Prop :=
  ∀ j, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ k in atTop, P j k (width t (a k))

theorem diagonal {P : ℕ → ℕ → Prop} (h : ∀ j, ∀ᶠ k in atTop, P j k) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧ ∀ᶠ k in atTop, P (m k) k := by
  classical
  let f (k : ℕ) := Nat.findGreatest (fun j => P j k) k
  refine ⟨f, tendsto_atTop.mpr fun j => ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop j, h j] with k hk he
    exact Nat.le_findGreatest (P := fun i => P i k) hk he
  · filter_upwards [h 0] with k hk
    exact Nat.findGreatest_spec (P := fun i => P i k) (Nat.zero_le _) hk

end Visitor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
