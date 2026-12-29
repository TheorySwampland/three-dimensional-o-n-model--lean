module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection.Terminal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Shift
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import ONModel3D.StatisticalMechanics.GibbsLimit

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection

open Critical MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Recovery.Letter
open Stress.Fixed
open Stress.Fixed.Construction.Mesh.Root

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

/-- Under the Gibbs state, projecting a shifted observable through its
child interior leaves its integral against an exterior factor unchanged. -/
theorem exterior (hν : IsFreeBoundaryState betaChi ν) (l : ℕ) (i : Site) {X A : Observable}
    (hx : Continuous X) (ha : Continuous A)
    (hs : DependsOn A ((Block.tile 0 l i : Set Site)ᶜ)) :
    (∫ σ, A σ * gibbsAverage (box (l-1)) X (StatisticalMechanics.shift (Block.center 0 l i) σ)
      ∂ν.toMeasure) =
    ∫ σ, A σ * X (StatisticalMechanics.shift (Block.center 0 l i) σ) ∂ν.toMeasure := by
  let c := Block.center 0 l i
  let D := StatisticalMechanics.move c (box (l-1))
  have ht : D ⊆ Block.tile 0 l i :=
    Finset.map_subset_map.mpr (Cut.box_subset (Nat.sub_le _ _))
  have hs' : DependsOn A (D : Set Site)ᶜ :=
    hs.mono (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr ht))
  have hfill (σ : Ω) (η : Pattern 2 D) : A (fillRegion D σ η) = A σ := by
    apply hs'
    intro z hz
    have hn : z ∉ D := hz
    simp only [fillRegion, dite_eq_right hn]
  have h := integral_gibbsAverage_mul (Λ := D) (free_isGibbs hν)
    (.of_continuous (hx.comp (continuous_shift c))) (.of_continuous ha) hfill
  change (∫ σ, A σ * ((gibbsAverage (box (l-1)) X) ∘ StatisticalMechanics.shift c) σ
    ∂ν.toMeasure) = _
  rw [gibbsAverage_shift hx.measurable]
  simpa only [Function.comp_apply, mul_comm] using h

variable {A : Type} [Fintype A] {l N : ℕ} {P : Sensor A 0 l} {V : Ω → A → ℝ}

theorem terminal_exchange_at (hν : IsFreeBoundaryState betaChi ν)
    (hp : ∀ i a, Continuous (fun σ => (P.read σ i).mass a))
    (v : Word A N) (hv : ∀ a, Continuous (fun σ => V σ a)) (j : ↥(box N)) :
    (∫ σ, tail P v j σ *
      Gain.Private.wall l V (StatisticalMechanics.shift (Block.center 0 l j.val) σ) (v j)
      ∂ν.toMeasure) =
    ∫ σ, tail P v j σ * V (StatisticalMechanics.shift (Block.center 0 l j.val) σ) (v j)
      ∂ν.toMeasure :=
  exterior hν l j.val (hv (v j)) (tail_continuous hp v j) (tail_outside P v j)

/-- The terminal word derivative is unchanged by projecting the signed
row at each observed child. -/
theorem terminal_exchange (hν : IsFreeBoundaryState betaChi ν)
    (hp : ∀ i a, Continuous (fun σ => (P.read σ i).mass a))
    (v : Word A N) (hv : ∀ a, Continuous (fun σ => V σ a)) :
    (∫ σ, ∑ j, tail P v j σ *
      Gain.Private.wall l V (StatisticalMechanics.shift (Block.center 0 l j.val) σ) (v j)
      ∂ν.toMeasure) =
    ∫ σ, ∑ j, tail P v j σ * V (StatisticalMechanics.shift (Block.center 0 l j.val) σ) (v j)
      ∂ν.toMeasure := by
  have hi (U : Ω → A → ℝ) (hu : ∀ a, Continuous (fun σ => U σ a)) (j : ↥(box N)) :
      Integrable (fun σ => tail P v j σ *
        U (StatisticalMechanics.shift (Block.center 0 l j.val) σ) (v j)) ν.toMeasure := by
    have hc := (tail_continuous hp v j).mul ((hu (v j)).comp (continuous_shift (Block.center 0 l j.val)))
    exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_finsetSum _ (fun j _ => hi (Gain.Private.wall l V) (Gain.Private.wall_continuous hv) j),
    integral_finsetSum _ (fun j _ => hi V hv j)]
  exact Finset.sum_congr rfl fun j _ => terminal_exchange_at hν hp v hv j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection
end
