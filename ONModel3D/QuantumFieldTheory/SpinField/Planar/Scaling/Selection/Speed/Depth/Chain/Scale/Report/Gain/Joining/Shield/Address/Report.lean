module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Component.Position

/-! Report a site only if the old leg fits its smaller protected ball. Otherwise use an address outside this finite register. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address

open Network Network.Flow Finset MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark)
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Acceleration.Start
open Acceleration.Start.Local (budget budget_nonneg Row)
open Stress.Fixed.Construction.Mesh.Root (embed)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ}
    {u v r B C K H c t : ℝ} {X Y U V : Finset Site} {a η θ : Wide}
    {w z : Flow.Family} {n m : ℕ} {i : Item} {x y : Site}

def skipped (X : Finset Site) := (Infinite.exists_notMem_finset X).choose

theorem skipped_out (X : Finset Site) : skipped X ∉ X :=
  (Infinite.exists_notMem_finset X).choose_spec

def fits (F : Frame κ) (v r : ℝ) (x : Site) (i : Item) :=
  ‖i.center-r • embed x‖ + F.protect * i.last F.ratio.val < v

def report (F : Frame κ) (u v r : ℝ) (X : Finset Site) (i : Item) : Site :=
  if fits F v r (Contact.cell F u r X i) i then Contact.cell F u r X i else skipped X

theorem measurable_report (F : Frame κ) (u v r : ℝ) (X : Finset Site) :
    Measurable (report F u v r X) := by
  have hc := Contact.measurable_cell F u r X
  have he := (measurable_of_countable (fun x : Site => r • embed x)).comp hc
  exact Measurable.ite
    (measurableSet_lt (((Item.measurable_center.sub he).norm).add
      ((Item.measurable_last _).const_mul _)) measurable_const) hc measurable_const

theorem unique_site (hf : Fit F) (hr : 0 < r) (h : u + v ≤ r)
    (hx : fits F u r x i) (hy : fits F v r y i) : x = y := by
  have ht := norm_sub_le_norm_sub_add_norm_sub (r • embed x) i.center (r • embed y)
  rw [← smul_sub,← map_sub,norm_smul,Real.norm_of_nonneg hr.le,
    Stress.Fixed.Construction.Mesh.Height.embed_norm,norm_sub_rev (r • embed x)] at ht
  unfold fits at hx hy
  have hp := mul_pos (Room.of_fit hf).pos (i.last_pos F.ratio_ge)
  have hz : ‖x-y‖ < 1 := by
    apply lt_of_mul_lt_mul_left _ hr.le
    linarith only [ht,hx,hy,h,hp]
  funext k
  have he := (norm_le_pi_norm _ k).trans_lt hz
  rw [Pi.sub_apply,Int.norm_eq_abs,← Int.cast_abs] at he
  have hh : |x k-y k| < 1 := by exact_mod_cast he
  rw [abs_lt] at hh
  omega

theorem cell (hw : Carrier F u r X w) (hi : i ∈ nodes w) :
    Contact.cell F u r X i ∈ X ∧ fits F u r (Contact.cell F u r X i) i := by
  obtain ⟨j,rfl⟩ := mem_nodes.mp hi
  exact Contact.cell_inside hw j

variable (hf : Fit F) (hr : 0 < r) (h : u + v ≤ r)
include hf hr h

theorem hit (hw : Carrier F u r X w) (hi : i ∈ nodes w) (hy : fits F v r y i) :
    report F u v r X i = y := by
  rw [report,unique_site hf hr h (cell hw hi).2 hy,ite_eq_left hy]

theorem passive (hy : Y ⊆ V) (hv : v ≤ u) (hw : Carrier F v r Y w) (hi : i ∈ nodes w) :
    report F u v r V i ∈ Y := by
  rw [hit hf hr h (hw.enlarge hv hy) hi (cell hw hi).2]
  exact (cell hw hi).1

theorem active (hx : X ⊆ V) (hw : Carrier F u r X w) (hi : i ∈ nodes w) :
    (report F u v r V i ∈ V ∧ report F u v r V i ∈ X ∧
        report F u v r X i = report F u v r V i) ∨
      (report F u v r V i ∉ V ∧ report F u v r X i ∉ X) := by
  by_cases hh : fits F v r (Contact.cell F u r X i) i
  · have hm := (cell hw hi).1
    rw [hit hf hr h (hw.enlarge le_rfl hx) hi hh,hit hf hr h hw hi hh]
    exact .inl ⟨hx hm,hm,rfl⟩
  have hz : ¬fits F v r (Contact.cell F u r V i) i :=
    fun h' => hh ((unique_site hf hr h (cell hw hi).2 h').symm ▸ h')
  right
  simp only [report,ite_eq_right hh,ite_eq_right hz]
  exact ⟨skipped_out _,skipped_out _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address
end
