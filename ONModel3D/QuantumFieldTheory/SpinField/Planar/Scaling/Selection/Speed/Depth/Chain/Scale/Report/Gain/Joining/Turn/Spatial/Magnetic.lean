module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Sockets

/-! The exact magnetic probe identity holds on mixed exterior covers and hence on the tests transported by the calibration query. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child

open Finset Network Network.Flow
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Packing (Grid gap_lower)
open Letter.Period.Magnetic.Report (center site site_inj Grading mesh_pos center_gap)
open Network.Flow.Slot (scale scale_lattice scale_le_one Mass)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Match.Stair (norm_point)
open Recovery.Letter (Word)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v : ℝ} {n m : ℕ}
    (ℓ : ℕ)
local notation "r" => Subtype.val (scale F ℓ)

open Letter.Period.Magnetic.Report (zone Step vacuum)
open Letter.Period.Magnetic.Recovery
open Acceleration.Support (Space)

variable {A Θ : Type} [Fintype A] [Fintype Θ] {Δ σ : ℝ}
    (S : Step F u Δ σ m A Θ) {K : Reference.Channel (width m) A}
    (Y : A → Mass F u)
variable (D : Grading F m) (hu : u < 1/2) (hp : 1 ≤ F.protect) (θ : Wide)
    (e : Fin n ↪ Grid m)
open Letter.Period.Magnetic.Initial (Separate Tested product_tested)
open Letter.Period.Magnetic.Initial.Place (blank stack_mem)
open Letter.Period.Magnetic.Recovery.Seed (separate_eq)
open Acceleration.Support (point single toSingle Fiber)
open Mark.Tree (nodes mem_nodes)
variable {O : Space F ((scale F ℓ).val/2) (scale F ℓ).val {0} →L[ℝ] ℝ}
open Acceleration.Menu (Signal Fits Size picked location)
open Letter.Period.Magnetic.Report (colors colors_apply)
open Letter.Period.Magnetic.Initial (projected)
variable {p : Flow.Pattern} {j i b k : ℕ} (s : Signal A F u Δ σ)
    {γ : ℝ} {h : Slot.Room F u θ γ}
open Letter.Period.Magnetic.Initial.Place (Invariant act Substitute)
open Letter.Period.Magnetic.Initial.Window (shrink)
open Acceleration.Support (toSlot originEquiv slot)
open Calibration.Symmetry
variable (o : F.Tables) (hi : Invariant F (Flow.value F.cost F.period_pos o θ.width))
    (hv : (scale F ℓ).val/2 < 1/2) {W : Flow.Family}
    (hw : Cube.Cover F ((scale F ℓ).val/2) W)
include hi hw in
theorem consistent_cover : Consistent F ℓ θ (against ℓ hp θ o hv W) := by
  refine ⟨⟨N.pre Acceleration.Support.slot Acceleration.Support.measurable_slot
    (Slot.readAt hp hv θ W o (F.slice o θ.width)),fun _ => rfl⟩,?_⟩
  intro x y hxy
  rw [against_point,against_point]
  refine hi Frame.unit _ _ (hw.join hp (slot x)) (hw.join hp (slot y)) ?_
  rw [act_unit,image_id,Mark.Tree.nodes_join,Mark.Tree.nodes_join,hxy]

include hi hw in
theorem magnetic_cover (h : Slot.Room F u θ γ) (hs : Size F r j i)
    (hf : Fits F u r m j i p) (hc : clearance F r m j i p)
    (he : r/(width m:ℝ)*F.ratio.val^k = (scale F i).val) (hk : k ≠ 0)
    (hb : Substitute h o s.R)
    (hY : ∑ a, s.input b a = vacuum F u θ)
    (hz : Mark.Orbit.project (colors s.mark (s.input b)) = colors s.mark (s.input b)) :
    ∑ w, against ℓ h.fit.one θ o hv W
        (word ℓ D h.upper h.fit.one θ (s.input b) w) * s.weight r m j i b k p w =
      against ℓ h.fit.one θ o hv W (Acceleration.Menu.clip (r/2) r
        (Acceleration.Menu.wordGraph h p r m j i (s.vector j i b k))) := by
  have hl : 0 < u := lt_of_lt_of_le (by norm_num) h.lower
  rw [raw_product ℓ (s.input b) D h.upper h.fit.one θ s hY
      (consistent_cover ℓ h.fit.one θ o hi hv hw) hf hl,
    clipped_projected ℓ θ s h hs hf b hk,map_smul,smul_eq_mul,
    mesh_product ℓ h k hs hf D hl he]
  simp only [against,ContinuousLinearMap.comp_apply,Acceleration.Support.toSlot_single]
  exact congrArg ((factor s j i b k)^p.size * ·) (mixed_many h k (Acceleration.Menu.inner hs h hf) hw hv o hi hb
    (colors s.mark (s.input b)) hz (template_open hs h hf hc) p.color)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
