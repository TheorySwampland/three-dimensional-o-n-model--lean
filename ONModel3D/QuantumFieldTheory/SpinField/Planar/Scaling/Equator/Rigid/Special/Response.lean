module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial.Response

/-! The averaged strain reading is still the linear response
when the magnetic labels move with independent velocities. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical NonGaussian Filter Stress.Fixed.Construction QFTInfra.Foundation
open Trace.Source.Local.Report
open Selection
open Selection.Observation.Estimate
open Selection.Observation.Estimate.Discrete.Common
open Selection.Observation.Estimate.Discrete.Common.Stokes (probe pairing linearArray full)
open Selection.Observation.Estimate.Ward
open Selection.Observation.Estimate.Ward.Stream (active reading)
open Selection.Observation.Estimate.Ward.Radial (averaged factor_eq response sample_eq)
open Response (mesh)
open Peak.Wall (terminal)
open Speed (spacing error)
open Discrete.Cover (horizon)

variable {ν : Mesh.Grid.Law} {n m M r k : ℕ} {w d u h : ℝ}
    {x : Fin m → Site} {v : Fin m → Point 2} {A : Stokes.Potential}

theorem linear (s : Response.Root.Scale n d h) (hν : IsFreeBoundaryState betaChi ν)
    (W : Mesh.Grid.Window) (H : Mesh.Grid.Marks) (hk : 4 ≤ (k:ℝ))
    (z : Spacing → Spacing) (hw : 0 ≤ w) (e : Probe n r M w u x v A)
    (l : Fin m → Fin 2) :
    (mesh n).val^3 * (∑ y ∈ active M r x,
      pairing ν (linearArray ν W H k d A h n y) y (probe z n h l x)) =
      (z (mesh n)).val ^ m * averaged ν
        (Mesh.sample (Mesh.Grid.Net.reading W ν H k) (fun _ => h) d n) l x n h M A := by
  rw [Finset.mul_sum]
  simp only [Stokes.linear_pairing s hν W H hk, factor_eq]
  rw [Finset.sum_comm,averaged,Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum,Special.reading_active hw e.region,mul_assoc]

theorem error_bound (s : Response.Root.Scale n d h) (hν : IsFreeBoundaryState betaChi ν)
    (W : Mesh.Grid.Window) (H : Mesh.Grid.Marks) (hk : 4 ≤ (k:ℝ))
    (z : Spacing → Spacing) (hw : 0 ≤ w) (e : Probe n r M w u x v A)
    (l : Fin m → Fin 2) :
    |(mesh n).val^3 * (∑ y ∈ active M r x,
        pairing ν (full ν W H k n h (Mesh.depth d h) A y) y (probe z n h l x)) -
      (z (mesh n)).val ^ m * averaged ν
        (Mesh.sample (Mesh.Grid.Net.reading W ν H k) (fun _ => h) d n) l x n h M A| ≤
    (mesh n).val^3 * ∑ y ∈ active M r x,
      |pairing ν (full ν W H k n h (Mesh.depth d h) A y) y (probe z n h l x) -
       pairing ν (linearArray ν W H k d A h n y) y (probe z n h l x)| := by
  have hb := pow_nonneg (mesh n).property.le 3
  rw [← linear s hν W H hk z hw e l,← mul_sub,← Finset.sum_sub_distrib,
    abs_mul,abs_of_nonneg hb]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hb

variable {α κ ξ σ : ℝ}

theorem estimated (hν : IsFreeBoundaryState betaChi ν)
    (W : Mesh.Grid.Window) (H : Mesh.Grid.Marks) (hk : 4 ≤ (k:ℝ))
    (hp : Mesh.Parameters α κ) (hd : 0 ≤ d) (hξ : 0 < ξ) (hξ₁ : ξ < 1)
    (hσ : 0 < σ) (hδ : ξ < 1/200 * (α/20) * κ) (m : ℕ) (p : ℝ) :
    ∀ᶠ t in atTop,
      let n := terminal t
      let h := reportScale α κ n
      let u := error ξ t ^ σ
      let r := Contact.width ξ (2*σ) t
      let M := horizon (spacing t) u
      let z := varianceUnit ν (Threshold.twoPoint_nonneg hν)
      let U := Mesh.sample (Mesh.Grid.Net.reading W ν H k) (reportScale α κ) d n
      ∀ {x : Fin m → Site} {v : Fin m → Point 2} {A : Stokes.Potential} {w : ℝ},
        0 ≤ w → Probe n r M w u x v A → ∀ l : Fin m → Fin 2,
          |response ν W H k n d h z l x M r A -
            (z (mesh n)).val^m * averaged ν U l x n h M A| ≤ error ξ t ^ p := by
  filter_upwards [Stokes.scale hp hd,Stokes.summed hν W H hk hp hd hξ hξ₁ hσ hδ
    (Stream.cost_pos m) m 13 p] with t hs ht
  intro n h u r M z U x v A w hw e l
  unfold U
  rw [sample_eq]
  exact (error_bound hs hν W H hk z hw e l).trans (ht e.apart A e.bound l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
