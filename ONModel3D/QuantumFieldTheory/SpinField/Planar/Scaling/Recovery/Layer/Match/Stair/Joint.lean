module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Calibrated

/-! A single step preserves the full-state neighborhood and passes
the local stability test. Only the fine marker is assumed near the
target. No neighborhood is required in the local free boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Stair

open MeasureTheory StatisticalMechanics Critical Filter
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale
open Scaling.Equator.Window.Ramp.Budget.Trial.Relay (FreeExterior)
open Band.Tree (combine one)
open Letter (Sensor)
open UniqueCFT.Report (Law)
open NonGaussian (betaChi)
local notation "Ω" => SpinConfiguration 2

variable {I E J : Type} [Fintype I] [Fintype E] [Fintype J] {T : (I → ℝ) → Law E}
    {ν : State} {ψ : RealTest} {e freq δ t s₀ s₁ η : ℝ}
    {f : I → RealTest} {j : I → Fin 2}

theorem Calibrated.joint (h : Calibrated ν ψ e freq δ s₀ s₁ η f j T t)
    (hν : IsFreeBoundaryState betaChi ν) (g : J → RealTest) :
    ∀ᶠ m : ℕ in atTop, ∀ {l : ℕ} {o : Site} {D : Type} [Fintype D]
      {P : Sensor D o l} {H : Fin 2 → D → ℝ} {F : Fin 2 → Ω → ℝ}
      {z : ℝ} {V : Finset Site},
      1 ≤ l → Marked ν ψ e freq δ P H F →
      multiplier ν m l z ∈ Set.Icc s₀ s₁ →
      (∀ π i, Region π o (combine m l) i → Accurate ν π o (combine m l) g i t) →
      ∀ hT : ∀ a, Continuous fun u => (T u).mass a,
        let R := (one P m (update m H z f j T g t)).output
        let Q := sensor ν o (combine m l) f j T hT
        (∀ i, (∫ σ, R.distance Q i σ ∂ν.toMeasure) ≤ η) ∧ R.Close Q V η := by
  filter_upwards [h g] with m hm
  intro l o D _ P H F z V hl hP hz hg hT R Q
  constructor
  · intro i
    have hπ : Region ν o (combine m l) i := FreeExterior.full hν _
    exact hm hl hP hz hπ (hg _ _ hπ) hT
  intro v _ i hi
  have hπ : Region (Letter.Change.free o (combine m l) v) o (combine m l) i :=
    Draw.reference _ _ hi
  exact hm hl hP hz hπ (hg _ _ hπ) hT

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Stair
end
