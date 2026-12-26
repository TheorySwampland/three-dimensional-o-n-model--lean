module

public import ONModel3D.StatisticalMechanics.Susceptibility.Board.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Torus
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Curvature
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutThreshold

/-! In zero field the conditional planar reading has expectation twice
the one-coordinate pair, including when either planar radius vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Seed

open MeasureTheory PhaseDiagram FixedCenter.Large
open QuantumFieldTheory.SpinField.Critical (spinSymmetric_of_isotropic)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {V E : Type} [Fintype V] [Fintype E]

theorem polar_mean (hij : i ≠ j) (u v : E → V) (J : E → ℝ) (x y : V) :
    LeeYang.mean (LayerBridge.Capacity.exchange u v J) (Board.polar u v i j J x y) =
      LeeYang.mean (LayerBridge.Capacity.exchange u v J)
        (fun σ => contact i j (σ x) (σ y)) := by
  have hc := Spectrum.continuous_contact i j x y
  have hm := Plane.mean_bracket (u := u) (v := v) (J := J) (h := 0) hij
    (Plane.visible_zero hij) continuous_const hc
  rw [Plane.energy_exchange] at hm
  refine Eq.trans (congrArg _ (funext fun σ => ?_)) hm
  simp only [Board.polar, Plane.contact_place, Plane.bracket_const_mul]

variable [AddCommGroup V]

theorem torus_coordinate (p : Site →+ V) (i : Fin N) (y : Site) :
    (∫ σ, (σ 0).val i * (σ (p y)).val i ∂(torusLaw N β p).toMeasure) =
      spinTwoPoint (torusState N β p) y / N := by
  have hs := spinSymmetric_of_isotropic (rotate_torusState (N := N) β p)
  have ht := hs.coordinate_pair (stationary_torusState N β p) i 0 y
  have hc (x : Site) := (EuclideanSpace.proj i).continuous.comp (continuous_spin N x)
  rw [sub_zero, torusState, integral_periodLaw _ _ (show Continuous fun σ : SpinConfiguration N =>
    (σ 0).val i * (σ y).val i from (hc 0).mul (hc y))] at ht
  simpa only [torusState, extendPeriod, map_zero] using ht

theorem polar_torus (hij : i ≠ j) (β : ℝ) (p : Site →+ V) (y : Site) :
    (∫ σ, Board.polar Prod.fst (FixedCenter.Large.target p) i j (fun _ => β) 0 (p y) σ
      ∂(torusLaw N β p).toMeasure) = 2 * spinTwoPoint (torusState N β p) y / N := by
  rw [← Spectrum.mean_action, Plane.action_eq, polar_mean hij, ← Plane.action_eq, Spectrum.mean_action]
  have hc (x : V) (a : Fin N) : Continuous fun σ : V → Spin N => (σ x).val a :=
    (EuclideanSpace.proj a).continuous.comp (continuous_subtypeVal.comp (continuous_apply x))
  have hi (a : Fin N) : Integrable (fun σ : V → Spin N => (σ 0).val a * (σ (p y)).val a)
      (torusLaw N β p).toMeasure :=
    ((hc 0 a).mul (hc (p y) a)).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [contact]
  rw [integral_add (hi i) (hi j), torus_coordinate, torus_coordinate]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Seed
end
