module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Zero.Maximum

/-!
# Uniform magnetic vanishing below degree three

Every subsequence has a further profile in the primary space at
energy three. A smaller growth degree forces that vector to vanish.
This does not require a multiplicity assumption at energy three.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

open NonGaussian Scaling Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.Field.CorrelationFunction
open Sphere (PlaneWord)
open scoped Classical

open Construction.Displacement

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2} {U : JointDistribution 2 (Fin 2)}
    {K : Kernel 2} {Δ B p : ℝ} {c : Part} {n : ℕ → ℕ} {V : Local c n}

theorem presents_below (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ) (ht : Current.BoundedTwist)
    (hs : Report.SingleBox ν) (hl : LegLaw Δ K (Visitor.pure K Δ B))
    (hn : Tendsto n atTop atTop) (hp : p < 3) (hd : V.Degree p)
    (H : ScalarStressKernel 2 (Fin 2)) : V.Presents ν z H 0 := by
  obtain ⟨q,hq,hg⟩ := strict_gain hν hS h ht hs
  have hc := magneticExtension_conformal hν hS h
  have hb := boundedOrbit hν hS h (fun m l x _ => congrFun (magneticExtension_spin K m l) x) hc
  have h₀ : max 0 p < 3 := max_lt (by norm_num) hp
  intro J d hd'
  by_contra! hbad
  obtain ⟨φ,hφ,hφ'⟩ := extraction_of_frequently_atTop hbad
  have hm := hn.comp hφ.tendsto_atTop
  have hd₁ := (hd.mono (le_max_right 0 p)).along hφ.tendsto_atTop
  obtain ⟨ψ,hψ,G,hz,_,hr,_⟩ :=
    exists_profile_of_pure hν hS h ht hm (le_max_left 0 p) hd₁ hl
  obtain ⟨v,⟨hv,_,he⟩,_⟩ := Mirror.identifies_of_sphere hν hS h ht hg hq
    (hm.comp hψ.tendsto_atTop) hz hr h₀.le
  rw [he h₀] at hv
  have hp' : ((V.along hφ.tendsto_atTop).along hψ.tendsto_atTop).Presents ν z H 0 := by
    apply hz.change
    intro m l y hy
    rw [hv.target_zero hc hb l hy, mul_zero, zero_mul]
  obtain ⟨j,hj⟩ := (hp' J d hd').exists
  exact hφ' (ψ j) hj

theorem invisible_below (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ) (ht : Current.BoundedTwist)
    (hs : Report.SingleBox ν) (hl : LegLaw Δ K (Visitor.pure K Δ B))
    (hn : Tendsto n atTop atTop) (hp : p < 3) (hd : V.Degree p) :
    V.Invisible ν (magneticTests z) :=
  (presents_below hν hS h ht hs hl hn hp hd (bareProbe K Δ)).invisible hν hS h hn

theorem zero_below (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ) (ht : Current.BoundedTwist)
    (hs : Report.SingleBox ν) (hl : LegLaw Δ K (Visitor.pure K Δ B))
    (hc : ClosedAt ν (magneticTests z) c 3) (hp : p < 3) :
    ZeroAt c p := by
  intro n hn V hd
  exact hc n hn V (hd.mono hp.le) (invisible_below hν hS h ht hs hl hn hp hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
