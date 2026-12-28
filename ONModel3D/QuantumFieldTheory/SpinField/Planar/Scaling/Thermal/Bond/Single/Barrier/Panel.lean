module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Fit.Rescale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Screen.Free

/-! The same finite white observation competes with the exact wall for
all inner marks. Rescaling the precision changes neither the table nor
any of the posterior scores. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier

open StatisticalMechanics NonGaussian MeasureTheory Critical Filter
open Equator.Window
open Stress.Fixed Stress.Fixed.Construction.Displacement
open Report.White.Predict (Coord)
open Recovery (location)
open Recovery.Block

variable {ν : Bond.State} {d r Z : ℝ}

def Competes (ν : Bond.State) (n : ℕ) (a : Spacing) (d : ℝ) (Y : Ramp.Panel) : Prop :=
  ∀ G : Bond.Observable, Gap.Report.Test G 1 → DependsOn G (inner n : Set Site) →
    ∃ q : Report.Gaussian.Table (Coord Y) → ℝ, Gap.Report.Test q 1 ∧
      let g := fun σ => Report.Gaussian.smooth q
        (Report.White.Predict.vector (Recovery.Panel.mass ν a) Y σ)
      copyPair ν (width 1 n) G G ≤
      2 * (∫ σ, G σ * g σ ∂ν.toMeasure) - (∫ σ, g σ * g σ ∂ν.toMeasure) + d

theorem rescale (hZ : 0 < Z) (X : ℝ) (Y : Ramp.Panel) :
    Report.White.Predict.vector Z (Recovery.Layer.rescale X Z Y) =
      Report.White.Predict.vector X Y := by
  funext σ i
  change Real.sqrt (Y.weight i.1.val / X * Z / Z) * (σ i.1.val).val i.2 =
    Real.sqrt (Y.weight i.1.val / X) * (σ i.1.val).val i.2
  rw [mul_div_cancel_right₀ _ hZ.ne']

private theorem compete {X : ℝ} {n : ℕ} {Y : Ramp.Panel}
    (hν : IsFreeBoundaryState betaChi ν) (a : Spacing) (hd : 0 < d)
    (hc : UniqueCFT.Entropy.cmi (Ramp.White.table hν X).H (Ramp.truth (inner n)) Y.read
      (Ramp.truth (outer n)) ≤ d^2/8) :
    Competes ν n a d (Recovery.Layer.rescale X (Recovery.Panel.mass ν a) Y) := by
  intro G hf hG
  obtain ⟨g,hg,h⟩ := compare hν hf hG hd hc
  have hp : 0 < Recovery.Panel.mass ν a := Threshold.boxSum_pos hν _
  let objective (v : SpinConfiguration 2 → Report.Gaussian.Table (Coord Y)) : Prop :=
    let z := fun σ => Report.Gaussian.smooth g (v σ)
    copyPair ν (width 1 n) G G ≤
      2 * (∫ σ, G σ * z σ ∂ν.toMeasure) - (∫ σ, z σ * z σ ∂ν.toMeasure) + d
  exact ⟨g,hg, (congrArg objective (rescale hp X Y)).mpr h⟩

theorem panel (hν : IsFreeBoundaryState betaChi ν) (hl : 1/8 < r) (hr : r < 1/4)
    (hd : 0 < d) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
      ∃ Y : Ramp.Panel, (Y.support : Set Site) ⊆ location (reciprocal n hn) ⁻¹' zone r ∧
        (∀ x ∈ Y.support, Y.weight x ∈ Set.Icc 0 M) ∧
        Competes ν n (reciprocal n hn) d Y := by
  obtain ⟨q,_,ht,hq⟩ := scales hr
  obtain ⟨L,hL,hs⟩ := Screen.free hν (Cover.count 1 (2*q)) (d^2/8) (by positivity)
  refine ⟨L * Fit.factor (2*q), mul_pos hL (Fit.factor_pos _), ?_⟩
  filter_upwards [ht.eventually_ge_atTop 1, ht.eventually hs] with n hk hm hn
  obtain ⟨h₁,h₂⟩ := hq n hk
  obtain ⟨T,hT,hb,⟨D,hD⟩,hz⟩ := cover hn hl hr hk h₂ h₁
  obtain ⟨Y,hY,hc⟩ := hm T hT hb
  let a := reciprocal n hn
  let X := boxSum ν (n/q)
  let Z := Recovery.Panel.mass ν a
  have hp : 0 < Z := Threshold.boxSum_pos hν _
  have he : Recovery.Layer.radius a ≤ 2*q*(n/q) := by
    simpa only [Recovery.Layer.radius, a, reciprocal, inv_inv, Nat.ceil_natCast] using h₁
  have hy := Recovery.Layer.rescale_fits hY (Threshold.boxSum_pos hν _) hp (Fit.mass_le hν hk he)
  exact ⟨Recovery.Layer.rescale X Z Y, (Finset.coe_subset.mpr hy.1).trans hz, hy.2,
    compete hν a hd (hc _ _ _ hD)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier
end
