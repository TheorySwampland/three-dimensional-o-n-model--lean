module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Collar.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Panel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Screen.Free

/-! The compact shell observation competes with the entire spherical wall for every bounded inner test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Collar

open StatisticalMechanics NonGaussian MeasureTheory Critical Filter
open Equator.Window
open Stress.Fixed Stress.Fixed.Construction.Displacement
open Report.White.Predict (Coord)
open Planar.Recovery (location)
open Planar.Recovery.Block

variable {ν : Bond.State} {d r : ℝ}

theorem panel (hν : IsFreeBoundaryState betaChi ν) (hl : 3/16 < r) (hr : r < 1/4)
    (hd : 0 < d) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
      ∃ Y : Ramp.Panel, (Y.support : Set Site) ⊆ location (reciprocal n hn) ⁻¹' compact r ∧
        (∀ x ∈ Y.support, Y.weight x ∈ Set.Icc 0 M) ∧
        Barrier.Competes ν n (reciprocal n hn) d Y := by
  obtain ⟨q,_,ht,hq⟩ := Barrier.scales hr
  obtain ⟨L,hL,hs⟩ := Screen.free hν (Cover.count 1 (2*q)) (d^2/8) (by positivity)
  refine ⟨L * Fit.factor (2*q),mul_pos hL (Fit.factor_pos _),?_⟩
  filter_upwards [ht.eventually_ge_atTop 1,ht.eventually hs] with n hk hm hn
  obtain ⟨h₁,h₂⟩ := hq n hk
  obtain ⟨T,hT,hb,⟨D,hD⟩,hz⟩ := cover hn hl hr hk h₂ h₁
  obtain ⟨Y,hY,hc⟩ := hm T hT hb
  let a := reciprocal n hn
  let X := boxSum ν (n/q)
  let Z := Recovery.Panel.mass ν a
  have hp : 0 < Z := Threshold.boxSum_pos hν _
  have he : Recovery.Layer.radius a ≤ 2*q*(n/q) := by
    simpa only [Recovery.Layer.radius,a,reciprocal,inv_inv,Nat.ceil_natCast] using h₁
  have hy := Recovery.Layer.rescale_fits hY (Threshold.boxSum_pos hν _) hp (Fit.mass_le hν hk he)
  refine ⟨Recovery.Layer.rescale X Z Y,(Finset.coe_subset.mpr hy.1).trans hz,hy.2,?_⟩
  intro G hf hG
  obtain ⟨g,hg,h⟩ := Barrier.compare hν hf hG hd (hc _ _ _ hD)
  let objective (v : SpinConfiguration 2 → Report.Gaussian.Table (Coord Y)) : Prop :=
    let z := fun σ => Report.Gaussian.smooth g (v σ)
    copyPair ν (width 1 n) G G ≤
      2 * (∫ σ, G σ * z σ ∂ν.toMeasure) - (∫ σ, z σ * z σ ∂ν.toMeasure) + d
  exact ⟨g,hg,(congrArg objective (Barrier.rescale hp X Y)).mpr h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Collar
end
