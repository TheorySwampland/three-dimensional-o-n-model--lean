module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response.Tally
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Region

/-! In a real neighborhood, integrate each paid density row over its native region. The majorant comes from the same table at that width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response

open Network Network.Flow
open Network.Flow.Room (Ample SoundAt Proper)
open Filter MeasureTheory Finset
open Acceleration.Support (Carrier Fiber)
open Transfer (Values)
open Transfer.RealArc (sampled shrink)
open QFTInfra.Foundation (Point)
open Start.Contact (raw)
open scoped Classical Topology

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {η : Wide}
    {o : F.Tables} {g : G.Tables} {c : ℝ} {d : ℕ}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    (e : Start.Local.Repricing F G c η o g x y)
local notation "R" => raw F o η x
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open Joint.Density (covered integrable cover_form ChargedAt)
variable {P : Type} [MeasurableSpace P] (E : F.Quantity o (Frame.Place d))
    (he : E.weight = F.placed d)
    (σ : P → Flow.Family) (hσ : Measurable σ)
    (Z : Set (P × Point 2)) (hZ : MeasurableSet Z)
    (a : Weight P)

local notation "B" => F.denseAt E he T.fine σ hσ Z hZ (fun _ => 1) measurable_const
  (fun _ => one_pos) a
local notation "H" => covered E T.fine σ hσ a

include e he

theorem region :
    ∀ᶠ τ in 𝓝 (0:ℝ), ∀ p : P, (σ p).1 ≠ 0 → ∀ w : Flow.Family,
      a.amp p = F.diagram.amp w → a.size p = F.diagram.size w →
      Room.Region F T F.bound (σ p) w (Prod.mk p ⁻¹' Z) 1 →
      ∀ j : Fin d,
        let f := fun y => F.grain (r := d) T.fine σ Z ((p,j),y) *
          E.form (R τ) (σ p,F.around T.fine (σ p) y,j)
        Integrable f ∧ (B).form (R τ) (p,j) = ∫ y, f y := by
  have ht := e.first.continuousAt.tendsto
  rw [e.left] at ht
  filter_upwards [((Slot.put_limit o η).comp ht).eventually (H).eval] with τ ht p hp w hc hs hq j
  intro f
  let Y := F.put o η.width (x τ)
  have hm := F.measurable_grain (r := d) T.fine hσ hZ
  have hf : Fair volume (F.grain T.fine σ Z) (fun _ => 1) F.bound (p,j) :=
    (hq.mass hp).fair (σ := σ) (Z := Z) (p := p) (f := fun _ => 1) j
  have h₁ : f = (fun y => F.grain T.fine σ Z ((p,j),y) * (H).form (R τ) ((p,j),y)) := by
    funext y
    unfold f
    by_cases hy : (p,y) ∈ Z
    · have hh : ChargedAt F T.fine σ a p y := by
        rw [ChargedAt,hc,hs]
        exact hq.price hp y hy
      rw [cover_form E he,ite_eq_left hh]
    simp only [Frame.grain,Set.indicator_of_notMem hy,zero_mul]
  rw [h₁]
  refine ⟨?_,Symbol.average_form (H) _ rfl hm _ _ _ _ hf⟩
  have hv : Measurable (fun y : Point 2 => (η,(p,j),y)) :=
    measurable_const.prodMk measurable_prodMk_left
  refine ((integrable hv (hf.integrable hm) ((H).map Y)).mul_const (a.level η p)).congr
    (.of_forall fun y => ?_)
  change _ * _ * a.level η p = _ * (H).form (R τ) ((p,j),y)
  rw [mul_assoc]
  exact congrArg (_ * ·) (ht η ((p,j),y))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response
end
