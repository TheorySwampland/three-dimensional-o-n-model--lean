module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Pack.Menu
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! One auxiliary family suffices for every fixed number of restarts.
The tests are selected before the width of the actual update. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged

open Reference MeasureTheory Filter NonGaussian Stress Critical
open Recovery.Letter Recovery.Layer.Match
open Recovery.Layer.Band.Tree (combine)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {ψ : RealTest} {μ : FieldLaw 2} {Δ t : ℝ} {c : Spacing}

theorem grow (m k : ℕ) {F : Filter ℕ} (hF : F ≤ atTop) :
    Tendsto (combine m)^[k] F atTop := by
  induction k with
  | zero => exact tendsto_id.mono_left hF
  | succ k ih =>
    rw [Function.iterate_succ']
    exact tendsto_atTop_mono (fun i => Nat.le_add_left _ _) ih

theorem menu (hν : IsFreeBoundaryState betaChi ν)
    (hc : ConformalLaw μ Δ) (hψ : Pack.Probe (μ.map (fun ω => c.val • ω)) ψ)
    (ht : 0 < t) (hu : t ≤ 1) :
    ∃ n : ℕ, ∃ g : ↥(box n) → RealTest, (∀ j x, 3/8 < ‖x‖ → g j x = 0) ∧
      ∀ {S : LatticeFamily} {F : Filter ℕ} {m : ℕ} {s₀ s₁ z : ℝ},
      IsRawField S → F ≤ atTop →
      (∀ k : ℕ, HasFieldLimit F (fun L => law ν S (boxUnit hν) (mesh ((combine m)^[k] L)))
        (μ.map (fun ω => c.val • ω))) →
      (∀ k : ℕ, ∀ᶠ L in F,
        Stair.multiplier ν m ((combine m)^[k] L) z ∈ Set.Icc s₀ s₁) →
      ∀ k : ℕ, ∀ᶠ L in F, Tag.Ready ν s₀ s₁ g m z t ((combine m)^[k] L) := by
  obtain ⟨K,A,B,α,C,hr,ha⟩ := rate hν
  obtain ⟨n,g,hg,h⟩ := Pack.menu hr ha Current.bounded_twist hc hψ ht hu
  refine ⟨n,g,hg,?_⟩
  intro S F m s₀ s₁ z hS hF hl hm k
  have he := h hS (grow m (k+1) hF) (hl (k+1))
  filter_upwards [(grow m k hF).eventually_ge_atTop 1,hm k,he] with L hL hM hA
  refine ⟨hL,hM,?_⟩
  intro π i hi
  rw [Function.iterate_succ_apply'] at hA
  exact hA π _ _ hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged
