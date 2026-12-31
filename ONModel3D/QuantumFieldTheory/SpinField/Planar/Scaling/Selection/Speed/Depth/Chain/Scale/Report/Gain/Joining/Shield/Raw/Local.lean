module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Input
import Mathlib.Tactic.Ring

/-! The ratio under an interior replacement is independent of all
outside data beyond the collar. This pointwise identity also applies
to boundary values of probability zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw

open Finset MeasureTheory StatisticalMechanics NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Scaling.Equator.Window.Ramp
open LayerBridge.Exterior (read)
open scoped Classical

variable {Λ V : Finset Site} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {x y u v : Pattern 2 Λ}

def AgreesOn (V : Finset Site) (x y : Pattern 2 Λ) : Prop :=
  ∀ i : ↥Λ, i.val ∈ V → x i = y i

def extend (x : Pattern 2 Λ) : SpinConfiguration 2 :=
  fillRegion Λ (Stress.Fixed.exterior 0) x

theorem AgreesOn.agree (h : AgreesOn V x y) (hv : V ⊆ Λ) :
    ∀ i ∈ V, extend x i = extend y i := by
  intro i hi
  rw [extend,extend,fillRegion,fillRegion,dite_eq_left (hv hi),dite_eq_left (hv hi)]
  exact h _ hi

theorem factor (hν : IsFreeBoundaryState betaChi ν) (hv : neighborhood V ⊆ Λ)
    (x : Pattern 2 Λ) :
    windowDensity 2 Λ (betaChi,ν) x =
      Budget.actual ν (Λ \ V) (extend x) * Layer.density V (extend x) := by
  have h : Λ \ (Λ \ V) = V := by
    have hi := (subset_neighborhood V).trans hv
    ext i
    simp only [mem_sdiff]
    exact ⟨fun ⟨ha,hb⟩ => Classical.byContradiction fun e => hb ⟨ha,e⟩,
      fun he => ⟨hi he,fun hi => hi.2 he⟩⟩
  have ht := Shell.factor (LayerBridge.Surface.inRegion_of_gibbs (free_isGibbs hν) Λ)
    (Subset.refl Λ) (sdiff_subset : Λ \ V ⊆ Λ) (by rwa [h]) (extend x)
  rw [h] at ht
  have he : read Λ (extend x) = x := Layer.fill_read ..
  unfold Budget.actual at ht
  rw [he] at ht
  exact ht

theorem swap (hν : IsFreeBoundaryState betaChi ν) (hv : neighborhood V ⊆ Λ)
    (hx : AgreesOn (Λ \ V) x u) (hy : AgreesOn (Λ \ V) y v)
    (ha : AgreesOn (neighborhood V) x v) (hb : AgreesOn (neighborhood V) y u) :
    windowDensity 2 Λ (betaChi,ν) x * windowDensity 2 Λ (betaChi,ν) y =
    windowDensity 2 Λ (betaChi,ν) u * windowDensity 2 Λ (betaChi,ν) v := by
  rw [factor hν hv x,factor hν hv y,factor hν hv u,factor hν hv v,
    Pinned.actual_known ν _ (hx.agree sdiff_subset),
    Pinned.actual_known ν _ (hy.agree sdiff_subset),
    Pinned.density_known V (ha.agree hv),Pinned.density_known V (hb.agree hv)]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw
end
