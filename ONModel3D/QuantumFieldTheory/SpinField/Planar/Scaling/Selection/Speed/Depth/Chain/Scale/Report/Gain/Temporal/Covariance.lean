module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Cluster.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Wall
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.History.Mass
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A centered local observable against the full exterior. Both
bounds are uniform in the number of observed angular sites. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal

open Critical Filter MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open Mesh.Grid (centered)
open Thermal.Exclusion.Wall.Prediction (Pin pin)
open QFTInfra.Lattice.MaximalCorrelation (translate)
open Stress.Fixed.Gap.Free.Reading

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

private theorem exterior {H B : ℝ} {s : ℕ} {X Y : Observable}
    (hν : IsFreeBoundaryState betaChi ν) (hH : 0 < H) (hp : Pin H)
    (hs : 0 < s) (hX : IsBoundedObservable X) (hx : DependsOn X (box s : Set Site))
    (hY : IsBoundedObservable Y) (hy : DependsOn Y (box s : Set Site)ᶜ)
    (hB : 0 ≤ B) (hb : ∀ σ, |Y σ| ≤ B) :
    |∫ σ, X σ * Y σ ∂ν.toMeasure| ≤ H * prediction X s * B := by
  have he : DependsOn Y {u | u - (0:Site) ∉ box (s-1)} := by
    apply hy.mono
    intro i hi
    rw [Set.mem_ofPred_eq,sub_zero]
    exact fun h => hi (Cut.box_subset (Nat.sub_le _ _) h)
  have hz (σ : SpinConfiguration 2) : QFTInfra.Lattice.MaximalCorrelation.translate 0 σ = σ := by
    funext x
    simp [QFTInfra.Lattice.MaximalCorrelation.translate]
  have hw := integral_wall_mul hν 0 hX hY he
  simp only [hz] at hw
  rw [hw,prediction_wall hX.1]
  let G := gibbsAverage (box (s-1)) X
  have hG : IsBoundedObservable G := hX.gibbsAverage _
  have hd : DependsOn G (box s : Set Site) :=
    (wall_dependsOn hs hX.1 hx).mono (Finset.coe_subset.mpr Finset.sdiff_subset)
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ σ, |G σ| * B ∂ν.toMeasure := integral_mono
      ((hG.mul hY).integrable ν).abs ((hG.integrable ν).abs.mul_const B) fun σ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hb σ) (abs_nonneg _)
    _ ≤ _ := by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (Chain.state_comparison hν hH hp hs hG hd) hB

theorem covariance (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C > (0:ℝ), ∀ᶠ r : ℕ in atTop, ∀ s : ℕ, 10*r ≤ s →
      ∀ X Y : Observable, ∀ A B : ℝ, 0 ≤ B →
        Measurable X → (∀ σ, |X σ| ≤ A) → DependsOn X (box r : Set Site) →
        Measurable Y → (∀ σ, |Y σ| ≤ B) → DependsOn Y (box s : Set Site)ᶜ →
      |∫ σ, (X σ - ∫ τ, X τ ∂ν.toMeasure) * Y σ ∂ν.toMeasure| ≤
        C * Real.sqrt ((r:ℝ)/s) * A * B := by
  obtain ⟨H,hH,hp⟩ := pin Current.bounded_twist
  obtain ⟨D,hD,hg⟩ := Cluster.gain hν Current.bounded_twist
  refine ⟨H*D,mul_pos hH hD,?_⟩
  filter_upwards [hg,eventually_gt_atTop 0] with r hgain hr s hs X Y A B hB hm hb hx hm' hb' hy
  have hX : IsBoundedObservable X := ⟨hm,A,hb⟩
  have hY : IsBoundedObservable Y := ⟨hm',B,hb'⟩
  have hl : DependsOn (centered ν X) (box s : Set Site) :=
    (Cluster.centered_support ν hx).mono (Finset.coe_subset.mpr (Cut.box_subset (by omega)))
  have hi : prediction X r ≤ A := by
    refine (prediction_le_integral hr hX.1 (hX.integrable _)).trans ?_
    exact (integral_mono (hX.integrable _).abs (integrable_const A) hb).trans_eq (by simp)
  refine (exterior hν hH hp (by omega : 0 < s) (Cluster.bounded_centered ν hX) hl hY hy hB hb').trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((hgain s hs X hX hx).trans (mul_le_mul_of_nonneg_left hi (by positivity))) hH.le) hB).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal
