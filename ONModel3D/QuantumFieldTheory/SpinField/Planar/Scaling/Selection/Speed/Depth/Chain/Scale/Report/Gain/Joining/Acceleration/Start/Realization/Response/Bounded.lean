module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response.Amplitude
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Estimate

/-! For a fixed original diagram the bulk cover has a common positive lower radius and its centers remain bounded on the prescribed finite region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response

open Network Network.Flow
open Network.Flow.Room (Ample SoundAt Proper)
open Filter MeasureTheory Finset
open Acceleration.Support (Carrier Fiber)
open Transfer (Values)
open Transfer.RealArc (column matrix sampled shrink)
open QFTInfra.Foundation (Point)
open Start.Contact (raw)
open scoped Classical Topology

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {η : Wide}
    {o : F.Tables} {g : G.Tables} {c : ℝ} {d : ℕ}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    (e : Start.Local.Repricing F G c η o g x y)
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open QFTInfra.Foundation (radius)
open Start.Local (region cap radii)
open Network.Volume (Space)
open Transfer.Bulk (ball bound mass domain bound_one Size)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {r u b : ℝ} (hb : Size G u r b) (w : Flow.Family) (X : Finset Site)

include hb in
theorem minimum (T : Tuning κ) :
    ∃ l > (0:ℝ), ∀ y : Space, l ≤ (ball G T b w y).2.val := by
  have h₁ : ∀ᶠ c in 𝓝[>] (0:ℝ), 0 < c ∧ c < b := Ioo_mem_nhdsGT hb.positive
  have h₂ : ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ i, c < radii w i :=
    eventually_all.mpr fun i => (eventually_lt_nhds
      (Start.Local.radii_pos w i)).filter_mono nhdsWithin_le_nhds
  obtain ⟨c,⟨hc,hu⟩,h⟩ := (h₁.and h₂).exists
  have hp := mul_pos (one_pos.trans_le (bound_one G T)) G.period_pos
  refine ⟨c/(bound G T*G.period),div_pos hc hp,fun y => (div_le_iff₀' hp).mpr ?_⟩
  refine le_trans ?_ (Start.Local.tone_large G (bound_one G T) hb.positive w y)
  rcases lt_or_ge (cap b w y) b with hy|hy
  · obtain ⟨i,hi⟩ := Start.Local.cap_witness hy
    exact (h i).le.trans ((le_max_right ..).trans_eq hi)
  exact hu.le.trans hy

include hb in
theorem body_region (T : Tuning κ) :
    ∃ H : ℝ, ∀ y ∈ Start.Local.region r X, QFTInfra.Foundation.radius (ball G T b w y).1 ≤ H ∧
      (ball G T b w y).2.val ≤ H := by
  have hu : ∀ᶠ H in atTop, ∀ i : ↥X, 2*(r/2 + ‖r • embed i.val‖) ≤ H :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  obtain ⟨H,hH,h⟩ := ((eventually_ge_atTop b).and hu).exists
  refine ⟨H,fun y hy => ⟨?_,?_⟩⟩
  · refine (Current.Multiple.radius_le_norm _).trans ?_
    have hn := norm_add_le (WithLp.ofLp y - r • embed (Start.Local.site r y))
      (r • embed (Start.Local.site r y))
    rw [sub_add_cancel] at hn
    exact (mul_le_mul_of_nonneg_left (hn.trans (add_le_add
      (Start.Local.site_near hb.spacing y) le_rfl)) zero_le_two).trans (h ⟨_,hy⟩)
  exact (Start.Local.tone_le G (bound_one G T) hb.positive w y).trans
    ((Start.Local.cap_le b w y).trans hH)

def body_mass (G : Frame κ) (T : Tuning κ) (b : ℝ) (w : Flow.Family) (y : Space) :=
  (domain G T).indicator (fun z => Transfer.Bulk.mass G T b z.1 z.2) (w,y)

theorem body_measurable (G : Frame κ) (T : Tuning κ) (b : ℝ) (w : Flow.Family) :
    Measurable (body_mass G T b w) :=
  (((measurable_subtypeVal.comp (Transfer.Bulk.measurable_ball G T b).snd).pow_const 3).inv.indicator
    (Transfer.Bulk.measurable_domain G T)).comp (measurable_const.prodMk measurable_id)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response
end
