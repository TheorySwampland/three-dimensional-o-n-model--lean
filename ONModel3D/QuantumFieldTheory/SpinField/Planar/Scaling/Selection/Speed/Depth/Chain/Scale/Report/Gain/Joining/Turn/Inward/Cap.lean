module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Inward.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Shift

/-! The clearance, local radius and vacancy test depend only on the
unordered diagram and are preserved by the simultaneous rotation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Inward

open Finset
open scoped Classical

open Network Network.Flow MeasureTheory
open Letter.Period.Magnetic (N)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open QFTInfra.Foundation (Point)
open Network.Volume (Space)
open Recovery.Letter.Restart.Symmetry (Group3 Signed site point_linear point_linear_apply)
open Calibration.Symmetry
open Acceleration.Support (Fiber)
open Acceleration.Start.Local (region region_measurable)
open Stress.Fixed.Construction.Mesh.Root (nearest)
open scoped Classical

variable {κ : Type} {F : Frame κ} {X Y : Finset Site} {g : Group3}
    {u r U T b : ℝ} {η θ : Wide}

open Acceleration.Start.Local (cap tone vacant centers radii)
open Letter.Period.Magnetic.Initial.Place (Clear)
open Mark.Tree (mem_nodes)

variable {w v : Flow.Family} (h : (nodes w).image (Cube.item g) = nodes v)

include h

theorem all_iff (A C : Item → Prop) (he : ∀ i, A i ↔ C (Cube.item g i)) :
    (∀ i, A (w.2 i)) ↔ ∀ j, C (v.2 j) := by
  constructor
  · intro hv j
    obtain ⟨z,hz,hh⟩ := mem_image.mp
      (show v.2 j ∈ (nodes w).image (Cube.item g) by rw [h]; exact mem_nodes.mpr ⟨j,rfl⟩)
    obtain ⟨i,rfl⟩ := mem_nodes.mp hz
    exact hh ▸ (he _).mp (hv i)
  intro hw i
  have h₁ : Cube.item g (w.2 i) ∈ nodes v := by
    rw [← h]
    exact mem_image_of_mem _ (mem_nodes.mpr ⟨i,rfl⟩)
  obtain ⟨j,hj⟩ := mem_nodes.mp h₁
  exact (he _).mpr (hj ▸ hw j)

theorem cap_eq (b : ℝ) (z : Space) : cap b v (Cube.spin g.1 z) = cap b w z := by
  have hz : v.1 = 0 ↔ w.1 = 0 := by
    have hh := (all_iff h (fun _ => False) (fun _ => False) (fun _ => Iff.rfl)).symm
    have hh₀ (n : ℕ) : (∀ _ : Fin n, False) ↔ n = 0 := by
      cases n with
      | zero => exact ⟨fun _ => rfl,fun _ i => Fin.elim0 i⟩
      | succ n => exact ⟨fun hh => (hh 0).elim,fun hh => (Nat.succ_ne_zero n hh).elim⟩
    exact (hh₀ _).symm.trans (hh.trans (hh₀ _))
  have he : Flow.reach (centers v) (radii v) (Cube.spin g.1 z) =
      Flow.reach (centers w) (radii w) z := by
    let d (y : Space) (i : Item) := max (dist y (Volume.center i.center)) i.first
    change sInf (Set.range fun i => d (Cube.spin g.1 z) (v.2 i)) =
      sInf (Set.range fun i => d z (w.2 i))
    refine congrArg sInf (Set.ext fun a => ?_)
    rw [Set.mem_range,Set.mem_range,← not_iff_not]
    simp only [not_exists]
    refine (all_iff h (fun i => d z i ≠ a) (fun i => d (Cube.spin g.1 z) i ≠ a) ?_).symm
    intro i
    simp only [d,Cube.first,Cube.center_item]
    change _ ↔ max (dist _ (Cube.spin g.1 (Volume.center i.center))) _ ≠ a
    rw [(Cube.spin g.1).isometry.dist_eq]
  simp only [cap,hz,he]

theorem tone_eq (F : Frame κ) (T b : ℝ) (z : Space) :
    tone F T b v (Cube.spin g.1 z) = tone F T b w z := by
  rw [tone,tone,cap_eq h]

theorem vacant_iff (F : Frame κ) (T b : ℝ) (z : Space) :
    (w,z) ∈ vacant F T b ↔ (v,Cube.spin g.1 z) ∈ vacant F T b := by
  simp only [Acceleration.Start.Local.vacant,Set.mem_ofPred_eq,tone_eq h]
  refine all_iff h (Clear F (WithLp.ofLp z,tone F T b w z)) (Clear F (WithLp.ofLp (Cube.spin g.1 z),tone F T b w z)) fun i => ?_
  simp only [Clear,Cube.center_item,Cube.last,Cube.hole]
  have h₁ : WithLp.ofLp (Cube.spin g.1 z) = point_linear g.1 (WithLp.ofLp z) := rfl
  rw [h₁,← map_sub,Cube.radius_spin]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Inward
end
