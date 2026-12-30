module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Screen.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Projection.Distant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Distance.Physical

/-! On a regular neighborhood the joint law with any exterior
record is approximated in total variation by a magnetic record
on the neighborhood and the original exterior observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open StatisticalMechanics Critical Uniqueness QFTInfra.Foundation
open NonGaussian (betaChi)
open Recovery (Cut location)
open Recovery.Block (Contains Generates)
open Recovery.Block.Distance (sample Gap One)
open Recovery.Cell (read Row)
open Metric (thickening)
open Collar (Stable)
open Screen (Accurate)
open scoped Classical Topology

namespace Magnetic

variable {ν : ProbabilityMeasure Patch.Spin} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {U : Ultrafilter ℕ} {h : Realizes ν S p u Q}
    {K E V : Set (Point 2)} {hK : IsCompact K} {s d : ℝ} {v : ℚ} {b : ℕ → Recovery.Cut}
    {a : ℕ → Spacing} {z : Spacing → Spacing}

theorem separated {A B C : ℕ → Set Site}
    (hg : Gap A B) (hc : ∀ n, C n ⊆ B n) : Gap A C := by
  obtain ⟨M,r,he⟩ := hg
  refine ⟨M,r,?_⟩
  filter_upwards [he] with n hn
  exact ⟨hn.1,hn.2.1.imp_right (fun h => (hc n).trans h),
    fun _ hx _ hy => hn.2.2 _ hx _ (hc n hy)⟩

theorem predicts {A B C : ℕ → Set Site}
    (ho : Recovery.Block.Distance.One A B ν S z a b) (hc : ∀ n, C n ⊆ B n) : Recovery.Block.Distance.One A C ν S z a b := by
  intro ε hε
  filter_upwards [ho ε hε] with m hm
  filter_upwards [hm] with n hn F hF hv hd
  exact hn F hF hv (hd.mono (hc n))

theorem sequence (hs : Stable hK ν a atTop s)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2)) (hv : s < v)
    (hb : Generates (thickening s K) Q b) (he : E ⊆ (thickening v K)ᶜ) (hd : 0 < d) :
    ∀ᶠ m in atTop, ∀ᶠ n in atTop, Accurate (location (a n) ⁻¹' thickening s K)
      (location (a n) ⁻¹' E) (sample S z a b m n) d := by
  let A n := location (a n) ⁻¹' thickening s K
  let B n := (location (a n) ⁻¹' thickening v K)ᶜ
  let C n := location (a n) ⁻¹' E
  have hc : Contains (thickening s K) a A := fun _ h => .of_forall fun _ => Set.preimage_mono h.2
  have hcb (n) : C n ⊆ B n := Set.preimage_mono he
  have hg := separated (Collar.gap hK ha hv) hcb
  have ho := predicts (Recovery.Block.Distance.of_noisy hν hS Metric.isOpen_thickening
    hc hb ha hl hQ (hs.noisy hν ha hv)) hcb
  obtain ⟨_,_,L,hL⟩ := hg.densities hν
  have hk := hL.mono fun _ h => h.1
  have heq : ν.toMeasure = vacuum := congrArg ProbabilityMeasure.toMeasure
    (free_unique hν NonGaussian.Threshold.free_at_chi)
  filter_upwards [Recovery.Block.Distance.estimate hν hS hg hk ho d hd,
    Recovery.Block.Distance.local_record hS z hb hc] with m hm hm'
  filter_upwards [hm,hm',hk] with n hn hn' hn''
  unfold Accurate
  rw [← heq]
  exact ⟨hn',L n,hn'',hn.le⟩

end Magnetic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward
end
