module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Trim.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Isotropy

/-! The dual unit on the actual lattice wall. For a bounded Borel
wall reading, its free first prediction is exactly the first absolute
moment weighted by the fourfold deletion density. -/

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
open Stress.Fixed (gibbsAverage gibbsAverage_finite)
open Stress.Fixed.Construction (cubeWall prediction_wall)
open Stress.Fixed.Construction.WallGate (wall_fill)
open Stress.Fixed.Construction.WallGate.Door (integral_factor)
open Stress.Fixed.Construction.Reverse (integral_cut_borel)
open NonGaussian.Threshold (free_at_chi)

variable {X : ι → Observable} {F : Observable} {k : ℕ}

theorem wall_prediction (hf : IsBoundedObservable F)
    (hd : DependsOn F (cubeWall k : Set Site)) :
    prediction F k = ∫ σ, |F σ| * density (4 * k) σ ∂vacuum := by
  have he (σ : SpinConfiguration 2) : gibbsAverage (box (k - 1)) F σ = F σ := by
    rw [gibbsAverage_finite hf.1,← integral_patternLaw]
    simp only [wall_fill hd,integral_const,probReal_univ,one_smul]
  have hh : DependsOn (fun σ => |F σ|) (box (4 * k) : Set Site) :=
    fun _ _ h => congrArg abs (hd.mono (Finset.coe_subset.mpr (Finset.sdiff_subset.trans
      (Critical.Cut.box_subset (show k ≤ 4 * k by omega)))) h)
  have hu := integral_cut_borel free_at_chi hf.abs hh (H := fun _ => 1)
    (.of_continuous continuous_const) (fun _ _ => rfl)
  simp only [mul_one,integral_factor] at hu
  rw [prediction_wall hf.1]
  simp_rw [he]
  exact hu.symm

/-- The bound applies to each lattice separately, and may grow
without bound as the lattice spacing goes to zero. -/
def UnitWall (k : ℕ) (F : Observable) : Prop :=
  IsBoundedObservable F ∧ DependsOn F (cubeWall k : Set Site) ∧
    (∫ σ, |F σ| * density (4 * k) σ ∂vacuum) ≤ 1

theorem wall_probe (h : ∀ᶠ j in l, UnitWall ⌊s * N j⌋₊ (X j)) : Probe l N s X := by
  filter_upwards [h] with j hj
  exact ⟨hj.1,hj.2.1.mono (Finset.coe_subset.mpr Finset.sdiff_subset),
    (wall_prediction hj.1 hj.2.1).trans_le hj.2.2⟩

theorem Decay.wall (h : Decay l m N V d C L) (hs : 0 < s)
    (hx : ∀ᶠ j in l, UnitWall ⌊s * N j⌋₊ (X j)) {y : ℝ} (hy : 0 < y) (hL : L * s < y) :
    ∃ G : ℝ, Tendsto (fun z => y ^ (2 * d) * pairing X V y z) (m.curry l) (𝓝 G) ∧
      |G| ≤ C * s ^ d :=
  h.normalized hs (wall_probe hx) hy hL

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
end
