module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cell.Narrow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Occurrence.Seam

/-! At each sampled seam the entire output is zero against a test vanishing on the narrower carrier. This also holds for every expansion coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Cell

open Network Network.Flow Network.Flow.Room MeasureTheory
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
open Acceleration.Start
open Finset
open scoped NNReal Classical

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {a₀ θ : Wide}
    {r u K c : ℝ} {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c a₀ o g x y}
    {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {s : F.Solvable ι T d o W}
    {hK : 0 ≤ K} {hc : 1 ≤ c} {v : ℝ → Fin d → ℝ}
    {b t : ℝ} {M : Rates} {m₁ : ℝ}

variable {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z]
    (A : Seam.Full e s hK hc v u r M m₁ t)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u) (hb : Bulk.Size G u r b)
    (hw : a₀.val < θ.val)

variable {X V Y : Finset Site} {D : Set (Flow.Family × Network.Volume.Space)}
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark)
set_option maxHeartbeats 800000
open Trace.Component
open Network.Flow.Mark.Tree (nodes)
open Filter
open scoped Topology
variable {a : Wide} {ℓ : Filter ℝ} [ℓ.NeBot] {v₀ : ℝ} {i : Site}
  {w : Fiber G u r X} {P : Table.Map (Site × Fiber G u r X)}

variable (hu : v₀ ≤ u) (h₀ : Carrier G v₀ r X w.val)
    (hP : ∀ x (y : Fiber G u r X), Carrier G v₀ r X y.val → P (x,y) = 0)

include hu hP h₀ h hs

theorem narrow_mark (hS : Intrinsic.Sample e T t ℓ)
    (ha : a₀.val ≤ a.val) {m : ℕ} (hm : IsMark w.val m) (x₀ : Site) (j : ℕ) :
    A.expansion.z j (Transfer.Shell.test P x₀) (a,m,w.val) = 0 := by
  let hs' : Contact.Setup G T v₀ := ⟨hs.ample,hs.fit,hs.templates,hu.trans hs.small⟩
  let p := (a,m,w.val)
  let B := Trace.Component.net c a P x₀
  have hz : ∀ y, Carrier G v₀ r X y → B y = 0 := by
    intro y hy
    unfold B Trace.Component.net Trace.Component.paid
    rw [dite_eq_left (hy.enlarge hu (Subset.refl X)),hP _ _ hy,mul_zero,zero_div]
  have hB : Diamond.Natural G v₀ r X B := fun _ _ hu' hv _ =>
    (hz _ hu').trans (hz _ hv).symm
  have hL : Diamond.Linked G v₀ r X X emptyGraph 0 B B := fun _ _ _ hy _ => by
    rw [hz _ hy,zero_mul]
  have hh : Opening.Common G v₀ r X X emptyGraph p p :=
    ⟨Side.same ..,hs.fit,h₀,h₀,hm,hm,rfl,by rw [empty_nodes,union_empty]⟩
  have ht : Tendsto id ℓ (𝓝 (0:ℝ)) := hS.punctured.trans nhdsWithin_le_nhds
  have ht' : Tendsto (fun z => t+z) ℓ (𝓝 t) := by
    simpa only [add_zero,id_eq] using! (tendsto_const_nhds (x := t)).add ht
  let L := (ContinuousLinearMap.apply ℝ ℝ (Transfer.Shell.test P x₀)).comp (Transfer.atRow p)
  refine terms_zero (u := fun n => L (A.expansion.z n)) hS.punctured ?_ j
  filter_upwards [ht.norm.eventually (gt_mem_nhds (show ‖(0:ℝ)‖ < (A.ρ:ℝ) by
    rw [norm_zero]; exact A.positive)),hS.eventually,ht'.eventually A.local_read] with z hz' hw' hr
  have hM := Intrinsic.material s hS.fit hS.placement hS.ample hw'
  have h₂ := hh.total hs' hL hS.aligned hM e v h rfl hB
  rw [zero_mul] at h₂
  have h₃ := hr.2 (p := p) w.property hm ha _ _ (Occurrence.reads a P hc x₀)
  rw [show p = (a,m,w.val) from rfl] at h₂ h₃
  unfold B at h₂
  rw [h₂,mul_zero] at h₃
  have he : L (A.D (t+z)) = 0 := (mul_eq_zero.mp h₃).resolve_left (Slot.price_pos ..).ne'
  simpa only [map_smul,smul_eq_mul,he] using (A.expansion.sum z hz').mapL L

theorem narrow_seam (hS : Intrinsic.Sample e T t ℓ)
    (ha : a₀.val ≤ a.val) (j : ℕ) (δ : ℝ) :
    N.eval _ ((Address.seamRow A hw δ X).run a j w) P = 0 := by
  rw [Address.seamRow,Address.seam_eval,Transfer.Shell.adjust,ite_eq_left ha]
  exact sum_eq_zero fun m hm => narrow_mark A h hs hu h₀ hP hS ha (mem_markSet.mp hm) _ j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Cell
end
