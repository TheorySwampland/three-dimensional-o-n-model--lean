module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin.Scale

/-! A passive placement sees the original compensated observer, even after the common scaling and order reversal needed for the marked reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin

open MeasureTheory Network Network.Flow Critical Finset
open QFTInfra.Foundation (Point Config)
open Reference (Reader)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Recovery.Letter.Restart (wide)
open Scaling.Selection.Letter.Period.Magnetic.Placement (Layout shift)
open Scaling.Selection.Letter.Period.Magnetic.Initial.Place (Valid Invariant act)
open Scaling.Selection.Letter.Period.Magnetic.Initial.Window (encoded)
open Mark.Tree (nodes nodes_join nodes_scale mem_nodes)
open Slot (Mass Local shrinkBy)
open Placed (Avoid ApartFrom Span Far)
open Precision
open scoped Classical
variable {κ : Type} {F : Frame κ} {u v s : ℝ} {ℓ N n : ℕ}
    {V : Finset Site} {L : Layout F u v n} {z w : Flow.Family}
    {θ : Wide} {o : F.Tables}
local notation "a₀" => Recovery.Letter.Bump.mesh N

/-- Use a sufficiently fine period mesh for both the selected positions and
all the protected legs of the old drawing. The empty families are allowed. -/
theorem common_span {m : ℕ} (G : Letter.Period.Magnetic.Report.Grading F m)
    (hm : 0 < m) (ℓ : ℕ) (V : Finset Site) (hw : Valid F w) :
    ∃ N, Span F ℓ V N ∧ Slot.ValidLocal F (3/8)
      (shrinkBy (Recovery.Letter.Bump.mesh N) w) := by
  let size := fun i => ‖(w.2 i).center‖ + F.protect * (w.2 i).last F.ratio.val
  obtain ⟨B,hB⟩ := (Set.finite_range size).bddAbove
  obtain ⟨L,hL⟩ := (V.finite_toSet.image (fun z => ‖z‖)).bddAbove
  obtain ⟨M,hM⟩ := exists_nat_ge (max B L)
  have hv : V ⊆ box M := fun z hz => mem_box_norm.mpr
    ((hL (Set.mem_image_of_mem _ hz)).trans ((le_max_right _ _).trans hM))
  obtain ⟨N,hN,hd,hp⟩ := Visit.fit G ℓ hm (2*M+1)
  obtain ⟨hV,hb⟩ := Placed.border hv hN
  have hc := valid_scale hp hw
  refine ⟨N,⟨hV,hd,hp,hb⟩,hc.1,hc.2,fun i => ?_⟩
  let a := Recovery.Letter.Bump.mesh N
  have hi : size i ≤ (M:ℝ)+1/2 :=
    (hB (Set.mem_range_self i)).trans ((le_max_left _ _).trans
      (hM.trans (le_add_of_nonneg_right (by norm_num))))
  change ‖((w.2 i).scale a).center‖ + F.protect * ((w.2 i).scale a).last F.ratio.val < _
  rw [Item.center_scale,Item.last_scale,norm_smul_of_nonneg a.property.le,
    mul_left_comm F.protect,← mul_add]
  exact (mul_le_mul_of_nonneg_left hi a.property.le).trans_lt
    ((Probe.small M hN).trans (by norm_num))

def Shields (F : Frame κ) (s : ℝ) (V : Finset Site) (w : Flow.Family) :=
  ∀ i : ↥V, ∀ p ∈ nodes w,
    s + F.protect*p.last F.ratio.val < ‖p.center - embed i.val‖

theorem compressed (hs : Shields F s V w) :
    ∀ i, (shrinkBy (a₀) w).2 i ∈ perimeter F N s V := by
  intro i z hz
  change _ + F.protect * ((w.2 i).scale (a₀)).last F.ratio.val ≤
    ‖((w.2 i).scale (a₀)).center - _‖
  rw [Item.center_scale,Item.last_scale,← smul_sub,norm_smul_of_nonneg (a₀).property.le,
    mul_left_comm F.protect,← mul_add]
  exact mul_le_mul_of_nonneg_left (hs ⟨z,hz⟩ _ (mem_nodes.mpr ⟨i,rfl⟩)).le (a₀).property.le

theorem restored (h : ApartFrom F (shrinkBy (a₀) w) z) :
    ApartFrom F (shrinkBy (wide N) z) w := by
  have he := reverse_apart (wide N) h
  rwa [wide_scale] at he

theorem graph_read (hi : Invariant F (Flow.value F.cost F.period_pos o θ.width))
    (hp : ∃ j : ℤ, (a₀).val = F.period^j)
    (hw : Valid F w) (hz : Valid F z) (ha : ApartFrom F (shrinkBy (a₀) w) z) :
    Flow.value F.cost F.period_pos o θ.width (Flow.join (shrinkBy (a₀) w) z) =
      Flow.value F.cost F.period_pos o θ.width (Flow.join (shrinkBy (wide N) z) w) := by
  have hu := valid_scale hp hw
  have ht := valid_scale (invert_period hp) hz
  refine hi (0,wide N) _ _
    ⟨Legal.join hu.1 hz.1 (fun i j => Or.inl (ha i j)),Slot.tuned_join _ hu.2 hz.2⟩
    ⟨Legal.join ht.1 hw.1 (fun i j => Or.inl (restored ha i j)),Slot.tuned_join _ ht.2 hw.2⟩ ?_
  rw [zero_act,← nodes_scale,Mark.scale_join,wide_scale,nodes_join,nodes_join,union_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin
end
