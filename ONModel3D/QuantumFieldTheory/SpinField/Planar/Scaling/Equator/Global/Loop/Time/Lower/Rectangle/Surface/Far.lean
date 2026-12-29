module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Surface.FarRecord
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Slit.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Finite
import Mathlib.Tactic.NormNum

/-! Information of a sampled disk with the entire exterior of a larger disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Surface

open Filter Metric Real MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open NonGaussian (betaChi)
open scoped Topology Classical

private theorem test_ball_mem (t : ℕ → ℝ) (ω : ℕ → Circle × ℂ) (r : ℝ)
    (i n : ℕ) (x : Sweep.Site) :
    x ∈ Contact.test t ω (ball (0 : ℂ) r) i n ↔ ‖position (ω i) x‖ < exp (t i)*r := by
  change x ∈ sites (ω i) (magnify (exp (t i)) (ball 0 r)) ↔ _
  rw [Seam.magnify_ball_zero (exp_pos _), mem_sites (window_ball _ _).bounded,
    mem_ball, dist_zero_right]

theorem far_cost_of_pose {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ}
    {U : Filter ℕ} {ω : ℕ → Circle × ℂ} {L ε : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (ht : Tendsto t U atTop)
    (hω : ∀ i, (ω i).2 ∈ Sweep.cell) (hL : 0 < L) (hε : 0 < ε) :
    ∃ R : ℝ, L < R ∧
      ∀ᶠ p in Light.mesh U,
        Light.Patch.cost (Contact.test t ω (ball (0 : ℂ) L))
          (fun i n => Plane.layer n \ Contact.test t ω (ball (0 : ℂ) R) i n) p ≤ ε := by
  let A := Contact.test t ω (ball (0 : ℂ) L)
  obtain ⟨R,hR,hrecord⟩ := far_record hν ht hω hL (half_pos hε) (fun i => A i 0)
    (fun i x hx => ((test_ball_mem t ω L i 0 x).mp hx).le)
  let D : Light.Patch := fun i n => Plane.layer n \ Contact.test t ω (ball (0 : ℂ) R) i n
  refine ⟨R,hR,Light.eventually_mesh.mpr ?_⟩
  filter_upwards [hrecord] with i hi
  filter_upwards [hi] with n hn
  have hD : D i n ⊆ Plane.layer n := Finset.sdiff_subset
  have hfar (x) (hx : x ∈ D i n) : exp (t i)*R ≤ ‖position (ω i) x‖ :=
    le_of_not_gt fun hx' => (Finset.mem_sdiff.mp hx).2 ((test_ball_mem t ω R i n x).mpr hx')
  obtain ⟨hd,hinfo⟩ := hn.2 (D i n) hD hfar
  have hlim := Light.Patch.limit (A := A) (C := D) i n hd hn.1 hD
  exact hlim.eventually_le_const (hinfo.trans_lt (half_lt_self hε))

theorem far_cost {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ}
    {U : Filter ℕ} {V : Ultrafilter Light.Index} {L ε : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hV : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t U atTop) (hL : 0 < L) (hε : 0 < ε) :
    ∃ R : ℝ, L < R ∧
      ∀ᶠ p in V,
        Light.Patch.cost (Contact.test t (fun _ => (1,0)) (ball (0 : ℂ) L))
          (fun i n => Plane.layer n \ Contact.test t (fun _ => (1,0)) (ball (0 : ℂ) R) i n) p ≤ ε := by
  obtain ⟨R,hR,h⟩ := far_cost_of_pose (ω := fun _ => (1,0)) hν ht
    (fun _ => (mem_cell 0).mpr (by norm_num)) hL hε
  exact ⟨R,hR,h.filter_mono hV⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Surface
end
