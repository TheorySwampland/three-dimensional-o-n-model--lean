module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Split
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Retained
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Joint.Bad
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Joint.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Submodular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.Wide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Fisher.Estimate
import Mathlib.Tactic.Positivity

/-! Fisher price of a pair of overlapping Gaussian tables, in every
row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Substitute

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Trial Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset UniqueCFT.Entropy
open NonGaussian (boxSum)
open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Entry old localH labels)
open Shell.Fisher (factor)
open Bridge (tags Limited)

variable {ν : Channel.State} {U Λ S T P L : Finset Site} {D K : Finset White.Tag}
    {A : Finset Magnetic.Tag} {F G B H : Finset Magnetic.Entry}
    {X M E C γ Z p e b : ℝ} {R : ℕ}

private theorem price_mono {Y : Panel} (a : Bridge.Calibration β ν E C γ)
    (hx : 0 < X) (hz : 0 ≤ Z) (hm : 0 ≤ M) (ht : Y.support ⊆ T) (R : ℕ) :
    Y.support.card * (Z / X) * (Shell.Fisher.factor E C γ * (1+M) *
      (NonGaussian.boxSum ν R / ((R:ℝ)+1)^3)) ≤
    T.card * (Z / X) * (Shell.Fisher.factor E C γ * (1+M) *
      (NonGaussian.boxSum ν R / ((R:ℝ)+1)^3)) := by
  have h₁ := Shell.Fisher.factor_pos a
  have h₂ := Row.boxSum_pos a.free R
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card ht)) (by positivity)) (by positivity)

namespace Comparison
open Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Comparison

/-- Price in a resampled region of an ambient finite volume. -/
theorem pair_finite (a : Bridge.Calibration β ν E C γ) (σ : SpinConfiguration 2)
    (hν : ResamplesWindow β U (volumeLaw β Λ 0 σ)) (hΛ : U ⊆ Λ) (Y₀ Y₁ : Panel)
    (s : Comparison (Magnetic.localH (volumeLaw β Λ 0 σ) X U) (Magnetic.old (truth P))
      (Magnetic.labels (White.labels L (remain Y₀ Y₁ T)) A) F B H p e)
    (hp : 0 ≤ p) (hu : p ≤ 1)
    (hg : Generated S (remain Y₀ Y₁ T)
      (Magnetic.old (truth P) ∪ (Magnetic.labels (White.labels L (remain Y₀ Y₁ T)) A ∪ F)))
    (hx : 0 < X) (hz : 0 ≤ Z) (hm : 0 ≤ M) (hr : Z / X ≤ M / NonGaussian.boxSum ν R)
    (hmass : (R:ℝ) * Thermal.m β ≤ 1)
    (hd : ∀ j ∈ Bridge.tags Y₀ ∪ Bridge.tags Y₁, j.1 ∈ U)
    (hv : Bridge.Limited (Bridge.tags Y₀ ∪ Bridge.tags Y₁) Z) (hs : S ⊆ U)
    (hc : ∀ x ∈ T, move x (box (R+1)) ⊆ Λ)
    (ht : ∀ x ∈ T, Disjoint S (move x (box R))) :
    Comparison (Magnetic.localH (volumeLaw β Λ 0 σ) X U) (Magnetic.old (truth P))
      (Magnetic.labels (White.labels L (Bridge.tags Y₀ ∪ Bridge.tags Y₁)) A)
      F B H p (e + 2 * (T.card * (Z / X) * (Shell.Fisher.factor E C γ * (1+M) *
        (NonGaussian.boxSum ν R / ((R:ℝ)+1)^3)))) := by
  apply s.pair Y₀ Y₁ (Magnetic.submodular hν X) hp hu hg
  intro K Y hk he hy h
  obtain ⟨hk₀,hk₁⟩ := union_subset_iff.mp hk
  exact (finite a σ hν Y hΛ hx hz hm hr hmass (fun j hj => hd j (hk₀ hj))
    ⟨covers Y hd hk₁, weight_bound Y hv hk₁⟩ (limited_subset hv hk₀)
    he hs h (fun x hx' => hc x (hy hx')) (fun x hx' => ht x (hy hx'))).trans
      (price_mono a hx hz hm hy R)

end Comparison

end

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset

open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Sample Tag On fill)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {ν : Channel.State} {J W P Z U L : Finset Site} {D : Finset White.Tag}
    {A : Finset Magnetic.Tag} {X : ℝ}

variable {E : Set Magnetic.Sample} {Q : Finset Site} {j : Magnetic.Tag} {v b c : ℝ}
    {K : Finset White.Tag} {B : Finset Magnetic.Tag}

/-- A bound for the intrinsic test gives both parts of the perturbation. -/
theorem Perturbation.joint (h : History β ν U L Z D A)
    (hj : j.2.1 ⊆ U)
    (hb : (Magnetic.law ν X A).real (Magnetic.Joint.bad β ν X U (L ∪ Z) D A j Q v) ≤ b) :
    Perturbation β ν X U L Z Q D A j v b (Magnetic.Joint.bad β ν X U (L ∪ Z) D A j Q v) :=
  ⟨⟨Magnetic.Joint.measurableSet_bad ..,Magnetic.Joint.bad_on ν X (L ∪ Z) Q v h.white h.trial hj⟩,hb,
    fun p hp => Magnetic.Joint.perturbation ν X U (L ∪ Z) D A p j Q v hp⟩

/-- A local test also suffices when the remaining reports do not
change either posterior channel at the inner wall. -/
theorem Perturbation.extend (d : Perturbation β ν X U L Z Q K B j v b E)
    (hk : K ⊆ D) (hb : B ⊆ A)
    (hp : ∀ p ∉ E,
      (∫ y, |Magnetic.nextDensity β ν X U (L ∪ Z) D A p Q y -
        Magnetic.nextDensity β ν X U (L ∪ Z) ∅ ∅ p Q y| ∂reference 2 Q) ≤ v ∧
      ∀ i, (Magnetic.prediction β ν X U (L ∪ Z) D A p j i -
        Magnetic.prediction β ν X U (L ∪ Z) ∅ ∅ p j i) ^ 2 ≤ v) :
    Perturbation β ν X U L Z Q D A j v b E :=
  ⟨d.observable.more hk hb,(d.observable.forget ν X hb).trans_le d.rare,hp⟩

end

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset

open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Sample Tag On fill)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {ν : Channel.State} {J W P Z U L : Finset Site} {D : Finset White.Tag}
    {A : Finset Magnetic.Tag} {X : ℝ}

open LayerBridge.Surface (InRegion)

variable {T Q : Finset Site} {j : Magnetic.Tag} {v b : ℝ} {K : Finset White.Tag} {B : Finset Magnetic.Tag}

/-- The exclusion depends only on reports supported inside the parent
region. All exterior reports stay in the mixed conditioning record. -/
theorem Perturbation.localize (h : Magnetic.Joint.Separated T K D B A)
    (hν : LayerBridge.Surface.InRegion β U ν) (hL : L ∪ Z ⊆ U) (hZ : Disjoint Z L)
    (ht : T ⊆ U \ (L ∪ Z)) (hn : neighborhood T \ T ⊆ L ∪ Z)
    (hq : Q ⊆ T) (hj : j.2.1 ⊆ T)
    (hb : (Magnetic.law ν X B).real (Magnetic.Joint.bad β ν X U (L ∪ Z) K B j Q v) ≤ b) :
    Perturbation β ν X U L Z Q D A j v b (Magnetic.Joint.bad β ν X U (L ∪ Z) K B j Q v) := by
  have hu := ht.trans sdiff_subset
  have w : History β ν U L Z K B :=
    ⟨(hν U (Subset.refl _)).window,subset_union_left.trans hL,
      subset_sdiff.mpr ⟨subset_union_right.trans hL,hZ⟩,
      fun i hi => hu (h.white_in i hi),fun i hi => (h.signs_in i hi).trans hu⟩
  exact (Perturbation.joint w (hj.trans hu) hb).extend h.white h.signs
    (fun p hp => Magnetic.Joint.localized h hν hL ht hn X p hq hj hp)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Substitute
end
