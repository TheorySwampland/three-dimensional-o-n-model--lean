module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Wall
import ONModel3D.StatisticalMechanics.GibbsLimit

/-! A probe can be projected onto its first wall before pairing
with a distant source. The resampling has unit wall cost, and uses
no information about the source beyond its support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open Filter MeasureTheory StatisticalMechanics
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Source (density)
open Wall (vacuum)
open scoped Topology

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ} {N : ι → ℕ}
  {V : ℝ → κ → ι → Wall.Observable} {d C L s : ℝ}
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Gap
variable {k t : ℕ} {X Z : Observable} {y M : ℝ}
open Stress.Fixed (gibbsAverage integral_gibbsAverage_mul)
open Stress.Fixed.Construction (cubeWall prediction_wall wall_dependsOn)
open Stress.Fixed.Construction.WallGate.Door (integral_factor)
open Stress.Fixed.Construction.Reverse (integral_cut_borel)
open NonGaussian.Threshold (free_at_chi)

variable {X : ι → Observable} {F : Observable} {k : ℕ}

def project (s : ℝ) (N : ι → ℕ) (X : ι → Observable) (j : ι) : Observable :=
  gibbsAverage (box (⌊s * N j⌋₊ - 1)) (X j)

theorem project_unit (hk : 0 < k) (hf : IsBoundedObservable F)
    (hx : DependsOn F (box k : Set Site)) (hu : prediction F k ≤ 1) :
    UnitWall k (gibbsAverage (box (k-1)) F) := by
  have h := hf.gibbsAverage (box (k-1))
  have hd := wall_dependsOn hk hf.1 hx
  refine ⟨h,hd,?_⟩
  let Z := gibbsAverage (box (k-1)) F
  have hh : DependsOn (fun σ => |Z σ|) (box (4 * k) : Set Site) :=
    fun _ _ he => congrArg abs (hd.mono (Finset.coe_subset.mpr (Finset.sdiff_subset.trans
      (Critical.Cut.box_subset (show k ≤ 4 * k by omega)))) he)
  have hp := integral_cut_borel free_at_chi h.abs hh (H := fun _ => 1)
    (.of_continuous continuous_const) (fun _ _ => rfl)
  simp only [mul_one,integral_factor] at hp
  rw [prediction_wall hf.1] at hu
  exact hp.trans_le hu

theorem Probe.project (hx : Probe l N s X) (hs : 0 < s) (hn : Tendsto N l atTop) :
    ∀ᶠ j in l, UnitWall ⌊s * N j⌋₊ (project s N X j) := by
  filter_upwards [hx,((tendsto_nat_floor_mul_atTop _ hs).comp hn).eventually
    (eventually_gt_atTop 0)] with j hj hk
  exact project_unit hk hj.1 hj.2.1 hj.2.2

theorem Probe.external (hx : Probe l N s X) (hs : 0 < s) (hn : Tendsto N l atTop)
    {y : ℝ} (hy : 2 * s < y)
    (hv : ∀ᶠ z in m.curry l, DependsOn (V y z.1 z.2) {x : Site | y / 2 * N z.2 ≤ ‖x‖}) :
    pairing (Exterior.project s N X) V y =ᶠ[m.curry l] pairing X V y := by
  refine eventually_curry_iff.mpr ?_
  filter_upwards [eventually_curry_iff.mp hv] with ε hε
  filter_upwards [hx,hε,hn.eventually (eventually_gt_atTop 0)] with j hj h h'
  have hp : (0 : ℝ) < N j := by positivity
  refine integral_gibbsAverage_mul (Λ := box (⌊s * N j⌋₊ - 1)) (free_isGibbs free_at_chi)
    hj.1 (.of_continuous (V y ε j).continuous) (fun σ η => h ?_)
  intro x hx
  change y / 2 * N j ≤ ‖x‖ at hx
  have hu : x ∉ box (⌊s * N j⌋₊ - 1) := by
    intro he
    have ha := Critical.mem_box_norm.mp (Critical.Cut.box_subset
      (Nat.sub_le ⌊s * N j⌋₊ 1) he)
    have hb := ha.trans (Nat.floor_le (mul_nonneg hs.le hp.le))
    exact ((mul_lt_mul_of_pos_right (show s < y / 2 by linarith) hp).trans_le hx).not_ge hb
  simp [fillRegion,hu]

theorem Decay.of_wall (hC : 0 < C) (hn : Tendsto N l atTop)
    (hv : ∀ y : ℝ, 0 < y → ∀ᶠ z in m.curry l,
      DependsOn (V y z.1 z.2) {x : Site | y / 2 * N z.2 ≤ ‖x‖})
    (h : ∀ s : ℝ, 0 < s → ∀ X : ι → Observable,
      (∀ᶠ j in l, UnitWall ⌊s * N j⌋₊ (X j)) →
      ∀ y : ℝ, 0 < y → L * s < y → ∃ F : ℝ,
        Tendsto (pairing X V y) (m.curry l) (𝓝 F) ∧ |F| ≤ C * s ^ d * y ^ (-(2 * d))) :
    Decay l m N V d C (max 2 L) := by
  refine ⟨hC,?_⟩
  intro s hs X hx y hy hL
  have hl := (mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le).trans_lt hL
  have hu := (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le).trans_lt hL
  obtain ⟨F,hF,hf⟩ := h s hs _ (hx.project hs hn) y hy hl
  exact ⟨F,hF.congr' (Probe.external hx hs hn hu (hv y hy)),hf⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
end
