module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Row.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Cell.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Digit.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Assembly.Single

/-! A finite controlled reset embedded in the angular matrix algebra
of the whole square is exactly the original layer projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Sample

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Critical (Spacing)
open Thermal.Exclusion.Detection.Positive (prior square)
open Positive.Disk (Exterior attach)
open Positive.Disk.Split (Mask Column actual)
open Positive.Cross.Plane (State)
open Equator.Plane (Bit block block_mono mem_block layer place)
open Equator.Plane.Bridge (area Row Config)
open Equator.Loop.Time.Light
open Planar.Recovery.Plane.Arm.Law (bits)
open Planar.Recovery.Plane.Arm.Product.Reset (reset reset_norm)
open Planar.Recovery.Plane.Contact (planePosition)
open Planar.Recovery.Plane.Hole.Project (entries Normalized)
open UniqueCFT.Entropy
open Angle (Within exchange flag)
open scoped Classical InnerProductSpace Topology Matrix.Norms.L2Operator

variable {h i : ℕ} {s : Finset Bit} {t : ℕ → ℝ} {a : ℕ → Spacing} {X Z : Set ℂ}

open Planar.Recovery.Plane
open Planar.Recovery.Plane.Arm.Law (bits_le bits_disjoint)

private theorem restrict_projection (p : Index) (hs : s ⊆ Patch.total p)
    (hx : bits a X p ⊆ s) (hz : bits a Z p ⊆ s) (hd : Disjoint X Z) :
    let v := Hole.Assembly.single (Hole.Layer.law p) hx hz
    Wave.onRegion hs (entries s (bits a X p) v) = (reset a X Z hd).val p := by
  intro v
  let Φ := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Row s)
  let M := entries s (bits a X p) v
  have hh := bits_disjoint a X Z p hd
  have h₁ : Φ M = Wave.onRegion (Finset.union_subset hx hz)
      (Hole.Project.control (bits a X p) (bits a Z p)
        (Hole.Assembly.single (Hole.Layer.law p) Finset.subset_union_left Finset.subset_union_right)) :=
    Hole.Assembly.single_local (Hole.Layer.law p) hx hz hh
  change Wave.onRegion hs M = _
  rw [← Φ.symm_apply_apply M,h₁]
  exact (Edge.onRegion_trans _ _ _).trans
    (Hole.Assembly.single_local (Hole.Layer.law p) (bits_le _ _ _) (bits_le _ _ _) hh).symm

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    (hh : 1 ≤ h) (he : ∀ j, (a j).val = (Real.exp (t j))⁻¹)
    (hf : Fits a X i h) (hg : Fits a Z i h) (hd : Disjoint X Z)

include hh he hf hg hν in
theorem finite_column {q : ℕ × ℕ} (hq : window h ⊆ layer q.1) :
    ∃ M : Matrix (Row (block q.2 (window h))) (Row (block q.2 (window h))) ℂ,
      ∃ c : Column (Scale.shell t X i h), ‖M‖ ≤ 1 ∧ c.Nonneg ∧
        Edge.Coarse.act _ M (i,q) = (reset a X Z hd).val (i,q) ∧
        ∀ U : Exterior h, ∀ r : Finset Bit, ∀ hr : Within h r, r ⊆ block q.2 (window h) →
          ∀ x : Row r, actual hh c.project (attach U (flag hr x)) =
            realPlane hν (Edge.digit hν _ M) (attach U (flag hr x)) := by
  let B := partition he hf hq
  let p : Index := (i,q)
  let d := bits a X p
  let s := block q.2 (window h)
  let u := Hole.Assembly.single (Hole.Layer.law p) (bit_subset hf q) (bit_subset hg q)
  have hn : Normalized s d u := Hole.Assembly.single_normal (Hole.Layer.law p)
    (bit_subset hf q) (bit_subset hg q) (bits_disjoint a X Z p hd)
  refine ⟨entries s d u,B.column hν hh hn,?_,B.column_nonneg hν hh hn (fun _ => Real.sqrt_nonneg _),?_,?_⟩
  · rw [← Matrix.l2_opNorm_toEuclideanCLM]
    exact Hole.Project.T_norm_le_one hn
  · have hs : s ⊆ Patch.total p := block_mono le_rfl hq
    rw [Edge.Coarse.act_of_subset _ hs]
    exact restrict_projection p hs (bit_subset hf q) (bit_subset hg q) hd
  intro U r hr hsub x
  exact B.actual_smaller hν hh hn U hr hsub x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Sample
end
