module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Uniform

/-! Uniform matching for the fixed update. Neither the choice of
regularization nor the lower side length depends on the fine
sensor, the center or the free graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Stair

open MeasureTheory StatisticalMechanics Critical Filter
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale
open Band.Tree (combine one)
open Letter (Sensor)
open UniqueCFT.Report (Law)
open Draw (Stable)
open Normalize (Slot)
local notation "Ω" => SpinConfiguration 2

variable {I E : Type} [Fintype I] [Fintype E] {T : (I → ℝ) → Law E}
    {ν : State} {ψ : RealTest} {e freq δ lo hi s₀ s₁ η K : ℝ}

def Calibrated (ν : State) (ψ : RealTest) (e freq δ s₀ s₁ η : ℝ)
    (f : I → RealTest) (j : I → Fin 2) (T : (I → ℝ) → Law E) (t : ℝ) : Prop :=
  ∀ {J : Type} [Fintype J] (g : J → RealTest), ∀ᶠ m : ℕ in atTop,
    ∀ {l : ℕ} {o : Site} {D : Type} [Fintype D] {P : Sensor D o l}
      {H : Fin 2 → D → ℝ} {F : Fin 2 → Ω → ℝ} {z : ℝ} {π : State} {i : Site},
    1 ≤ l → Marked ν ψ e freq δ P H F →
    multiplier ν m l z ∈ Set.Icc s₀ s₁ →
    Region π o (combine m l) i → Accurate ν π o (combine m l) g i t →
    ∀ hT : ∀ a, Continuous fun u => (T u).mass a,
      (∫ σ, (one P m (update m H z f j T g t)).output.distance
        (sensor ν o (combine m l) f j T hT) i σ ∂π.toMeasure) ≤ η

theorem Uniform.calibrated (h : Uniform ν ψ e freq δ lo hi)
    (hν : IsFreeBoundaryState NonGaussian.betaChi ν) (hl : 0 < lo) (hh : lo ≤ hi)
    (hs₀ : 0 < s₀) (hs₁ : s₀ ≤ s₁) (he : 0 < η)
    (f : I → RealTest) (j : I → Fin 2) (hT : Stable T K) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ Calibrated ν ψ e freq δ s₀ s₁ η f j T t := by
  obtain ⟨M,hm,hM⟩ := main_bound hν f
  obtain ⟨t,ht,hb,hc⟩ := Normalize.choose hT hm hl hh hs₀ hs₁ (half_pos he)
  refine ⟨t,ht,hb,?_⟩
  intro J _ g
  obtain ⟨ξ,hξ,hq⟩ := hc J
  obtain ⟨W,hw⟩ := weights f g
  have hs := hs₀.trans_le hs₁
  have hr := Normalize.stable J hT ht hb
  have hu := Filter.eventually_all.mpr
    (fun d : Slot I J => error hν (bundle f g d) hs hξ)
  filter_upwards [h hr W s₁ η he,hu] with m hm' hu'
  intro l o D _ P H F z π i hL hP hz hπ ha hT'
  have hs' := (abs_of_pos (hs₀.trans_le hz.1)).trans_le hz.2
  obtain ⟨c,hc',hm''⟩ := hm' hL hP
  refine hm'' hs' (hw m) hπ ?_
  refine hq (X := total ν o (combine m l) f g j i)
    (Y := coarse ν o l m z f g j i) hc' hz
    (continuous_readings ..) (continuous_coarse ..) (hM hπ.inside g j) ha ?_
  exact fun d => hu' d hπ.inside hs' (color J j d)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Stair
end
