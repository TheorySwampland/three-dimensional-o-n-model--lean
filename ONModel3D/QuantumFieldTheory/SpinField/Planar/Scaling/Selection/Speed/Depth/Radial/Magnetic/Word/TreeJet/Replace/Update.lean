module

public import ONModel3D.StatisticalMechanics.GibbsLimit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Tower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker.Product

/-! A larger Gibbs update preserves every smaller update of a translated leg with an exterior spectator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open WallGate.Door (predict)
open StatisticalMechanics (move)
open Meet.Marker (word mix rest)
open Finset
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {μ : ProbabilityMeasure Ω} {x : Site} {n r : ℕ}
    {H X Y : Observable} {C D K η : ℝ}


def Fixes (μ : ProbabilityMeasure Ω) (U : Finset Site) :=
  ∀ X : Observable, IsBoundedObservable X →
    (∫ σ, X σ ∂μ.toMeasure) = ∫ σ, gibbsAverage U X σ ∂μ.toMeasure

variable {U V : Finset Site}

theorem Fixes.smaller (h : Fixes μ V) (hu : U ⊆ V) : Fixes μ U := by
  intro X hx
  rw [h X hx, h (gibbsAverage U X) (hx.gibbsAverage _),gibbsAverage_tower hu hx]

theorem full (h : IsFreeBoundaryState betaChi μ) (U : Finset Site) : Fixes μ U :=
  fun _ hx => StatisticalMechanics.integral_update_of_gibbs (StatisticalMechanics.free_isGibbs h) U (hx.integrable _)

theorem finite (hn : 0 < n) : Fixes (freeCube n) (box (n-1)) :=
  fun _ hx => PreservesWall.integral (wallKernel_preserves hn) (hx.integrable _)

theorem Fixes.exterior (h : Fixes μ U) (hx : IsBoundedObservable X)
    (hy : IsBoundedObservable Y) (hs : DependsOn Y (U : Set Site)ᶜ) :
    (∫ σ, X σ * Y σ ∂μ.toMeasure) = ∫ σ, gibbsAverage U X σ * Y σ ∂μ.toMeasure := by
  rw [h _ (hx.mul hy)]
  have he (σ : Ω) (a : Pattern 2 U) : Y (fillRegion U σ a) = Y σ :=
    hs fun _ hu => dite_eq_right hu
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change gibbsAverage U (fun τ => X τ * Y τ) σ = _
  simp only [gibbsAverage_finite hx.1,gibbsAverage_finite (hx.mul hy).1,
    ← StatisticalMechanics.integral_patternLaw,he,integral_mul_const]

def relocate (x : Site) (X : Observable) : Observable :=
  X ∘ StatisticalMechanics.shift x

theorem Fixes.at_site (h : Fixes μ (StatisticalMechanics.move x (box (r-1))))
    (hx : IsBoundedObservable X) (hy : IsBoundedObservable Y)
    (hs : DependsOn Y (StatisticalMechanics.move x (box r) : Set Site)ᶜ) :
    (∫ σ, relocate x X σ * Y σ ∂μ.toMeasure) =
    (∫ σ, relocate x (predict r X) σ * Y σ ∂μ.toMeasure) := by
  have hu : StatisticalMechanics.move x (box (r-1)) ⊆ StatisticalMechanics.move x (box r) :=
    Finset.map_subset_map.mpr (Critical.Cut.box_subset (Nat.sub_le ..))
  unfold relocate predict
  rw [gibbsAverage_shift hx.1]
  exact h.exterior (hx.translate x) hy (hs.mono (Set.compl_subset_compl.mpr (coe_subset.mpr hu)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace
end
