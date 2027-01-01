module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Spot.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Polar.Average
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Represent a point probe by a convex combination of translated single-spin means. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Spot

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut_mem cut_one)
open Source.Motion (D D_pos)
open Source.Lattice (chartDecay chartDecay_pos Window)
open QFTInfra.Foundation (Point radius)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Frame} {w : Window}
    {s t E B C R d h : ℝ} {x y c : Point 2}

variable {i k : Site}


open Equator.Quiet.Profile.Insertion (CompactSource PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (site_nonneg covered_weight point_sum
  fraction_sum fraction_zero fraction_mem covers_compact covers_box mean_sum)
open Source.Insertion (mean_smul)

def pointMean (F : Frame) (t : ℝ) (f : Point 2 → ℝ) (x : Point 2) :=
  amp F.ν F.t / amp F.ν (F.t+t) * F.mean f (F.point x)

variable {f : Point 2 → ℝ} {Λ : Finset Site}

theorem site_local (hρ : 0 < F.ρ) (hf : CompactSource f) : Grid.Local (F.site f) := by
  obtain ⟨Ω,h⟩ := covers_compact F hf.compact
  exact ⟨Ω,h.site_support hρ⟩

theorem weight (hρ : 0 < F.ρ) (hf : CompactSource f) :
    F.weight f = Grid.tilt (F.site f) := by
  obtain ⟨Ω,h⟩ := covers_compact F hf.compact
  funext σ
  exact congrArg exp ((h.field_eq hρ hf.integrable σ).trans (Grid.field_eq (h.site_support hρ) σ).symm)

theorem pointMean_eq (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ) (hf : CompactSource f)
    (t : ℝ) (hΛ : F.Covers x Λ) :
    pointMean F t f x = ∑ i ∈ Λ, F.fraction x i *
      Grid.center F.ν (F.t+t) (Grid.shifted (F.site f) i) := by
  let X := fun i => (F.fraction x i / amp F.ν F.t) • Grid.spin i
  have hx (i : Site) : IsBoundedObservable (X i) :=
    (IsBoundedObservable.of_continuous (Grid.continuous_spin_at i)).smul _
  have hp : F.point x = ∑ i ∈ Λ, X i := by
    funext σ
    rw [point_sum hρ hΛ,Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [X,Grid.spin,Pi.smul_apply,smul_eq_mul]
    ring
  rw [pointMean,hp,mean_sum (covered_weight hρ hf) hx,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold X
  rw [mean_smul,Grid.center,← Grid.translation hν (site_local hρ hf) i,
    Frame.mean,weight hρ hf,Grid.reading]
  have ha := amp_pos F.ν F.t
  field_simp

theorem pointMean_bound (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hf : CompactSource f) {a : ℝ}
    (hi : ∀ i, dist (F.position i) x ≤ F.ρ + exp (-F.t) →
      |Grid.center F.ν (F.t+t) (Grid.shifted (F.site f) i)-a| ≤ C) :
    |pointMean F t f x-a| ≤ C := by
  let Λ := box ⌈(‖x‖ + F.ρ + exp (-F.t)) * exp F.t⌉₊
  have hΛ : F.Covers x Λ := covers_box (Nat.le_ceil _)
  have hz (b : ℝ) : ∑ i ∈ Λ, F.fraction x i*b = b := by
    rw [← Finset.sum_mul,fraction_sum hρ hΛ,one_mul]
  rw [pointMean_eq hν hρ hf t hΛ,← hz a,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  refine le_trans ?_ (hz C).le
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg (fraction_mem hρ x i).1]
  rcases le_or_gt (dist (F.position i) x) (F.ρ+exp (-F.t)) with he|he
  · exact mul_le_mul_of_nonneg_left (hi i he) (fraction_mem hρ x i).1
  rw [fraction_zero hρ he,zero_mul,zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Spot
end
