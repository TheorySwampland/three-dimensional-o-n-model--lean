module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Continuous
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Quadrature

/-! A square bound and convergence against separated magnetic trials
suffice for a strong square-integrable family of moving test weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical MeasureTheory Filter QFTInfra.Foundation
open scoped Topology
namespace Response

variable {n : ℕ} {U : Set (Point 2)} {K S : Set (Config 2 n)}
    {ι : Type*} {l : Filter ι} {μ : Measure (Config 2 n)}
    {F : ι → Config 2 n → ℝ} {f w : Config 2 n → ℝ}

abbrev domain (D : Set (Point 2)) (n : ℕ) := Thermal.Infrared.Moving.Quadrature.law D n

variable {D : Set (Point 2)}

theorem Trial.compact_tensor {g : Fin n → RealTest} (h : Trial U g) :
    IsCompact (tsupport (tensor g)) :=
  (isCompact_pi_infinite (s := fun i => tsupport (g i)) h.compact).of_isClosed_subset
    (isClosed_tsupport _) fun _ hx => tensor_support hx

structure Probed (l : Filter ι) (D U : Set (Point 2)) (F : ι → Config 2 n → ℝ)
    (f : Config 2 n → ℝ) : Prop where
  compact : IsCompact D
  opened : IsOpen U
  continuous : ContinuousOn f (safe U n)
  bounded : ∃ M : ℝ, ∀ᶠ i in l, MemLp (F i) 2 (domain D n) ∧ cost (domain D n) (F i) ≤ M
  tested : ∀ g : Fin n → RealTest, Trial U g →
    Tendsto (fun i => ∫ z, F i z * tensor g z ∂domain D n) l
      (𝓝 (∫ z, f z * tensor g z ∂domain D n))

namespace Probed

variable (h : Probed l D U F f)
include h

theorem continuous_tested (w : Config 2 n → ℝ) (hw : Continuous w)
    (hc : HasCompactSupport w) (hs : tsupport w ⊆ safe U n) :
    Tested l (domain D n) F f w := by
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr h.compact.measure_lt_top.ne
  obtain ⟨M,hM⟩ := h.bounded
  refine continuous_test (isCompact_pi_infinite (s := fun _ : Fin n => D)
    (fun _ => h.compact)) (Thermal.Infrared.Moving.Quadrature.inside h.compact n) h.opened hM h.continuous ?_ hw hc hs
  intro g hg
  have hu := hg.compact_tensor
  have ht := tensor_continuous g
  refine ⟨local_integrable hu (h.continuous.mono hg.support) ht Set.Subset.rfl,?_,
    h.tested g hg⟩
  exact hM.mono fun _ hi => hi.1.integrable_mul (local_square hu ht Set.Subset.rfl)

theorem test (hw : MemLp w 2 (domain D n)) (hc : ContinuousOn w (safe U n))
    (hs : ∀ᵐ z ∂domain D n, z ∈ safe U n ∨ w z = 0)
    (hi : Integrable (fun z => f z*w z) (domain D n)) :
    Tested l (domain D n) F f w := by
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr h.compact.measure_lt_top.ne
  exact weak (safe_open h.opened n) h.bounded.choose_spec h.continuous_tested hw hc hs hi

theorem variable_test (hw : MemLp w 2 (domain D n)) (hc : ContinuousOn w (safe U n))
    (hs : ∀ᵐ z ∂domain D n, z ∈ safe U n ∨ w z = 0)
    (hi : Integrable (fun z => f z*w z) (domain D n))
    {W : ι → Config 2 n → ℝ} (hm : ∀ᶠ i in l, MemLp (W i) 2 (domain D n))
    (he : Tendsto (fun i => cost (domain D n) (fun z => W i z - w z)) l (𝓝 0)) :
    Tendsto (fun i => ∫ z, F i z * W i z ∂domain D n) l (𝓝 (∫ z, f z * w z ∂domain D n)) :=
  variable_weight h.bounded.choose_spec hw (h.test hw hc hs hi) hm he

end Probed

end Response

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
