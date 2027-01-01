module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Join

/-! Evaluate the full transition near its center and also at the original parameter. Both tests can depend on the cell recorded by the row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Seam

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology NNReal


open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

open Transfer (Pair)
open Transfer.Shell (Root)

variable {p : Root} {Y : Finset Site} {x : Site} {s : Flow.Sphere}
    {b : Pair F} {a₀ : Wide}

open Transfer (Values)
open Transfer.RealArc (Stage Rates)
open Precision.Seed (Bare)
open Network.Volume (Space)

variable {G : Frame κ} {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Local.Repricing F G c a₀ o g x y}

variable {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {Z : F.Solvable ι T d o W}
    {v : ℝ → Fin d → ℝ} {hK : 0 ≤ K} {hc : 1 ≤ c} {H b t M : ℝ}
    {θ : Wide} {C : Rates} {E : Set (Flow.Family × Space)}

namespace Full

variable (A : Full e Z hK hc v u r C M t) (h : Ample G T K)
    (hs : Start.Contact.Setup G T u) (hb : Transfer.Bulk.Size G u r b)
    (hw : a₀.val < θ.val) (hE : MeasurableSet E)

def response (e : Local.Repricing F G c a₀ o g x y) (Z : F.Solvable ι T d o W)
    (v : ℝ → Fin d → ℝ) (b : ℝ) (E : Set (Flow.Family × Space)) (z : ℝ)
    (a : Wide) (w : Fiber G u r X) (V : Site → Values) :=
  Stage.response e Z v b E z a w V + reading (Actual.all e Z v) z a w V

def Evaluation (z : ℝ) : Prop :=
  ∀ {a : Wide}, a₀.val ≤ a.val → ∀ {X : Finset Site} (w : Fiber G u r X)
    (P : Table.Map (Site × Fiber G u r X)) (V : Site → Values),
    (∀ y, Slot.price G a.val y.2.val * P y = Transfer.amount c y.2.val * V y.1 y.2.val) →
    Transfer.RootPair (A.bare h hs hb hw hE X) z a c w P (response e Z v b E (t+z) a w V)

theorem paired {z : ℝ} (hz : A.stage.Small z) (hz' : ‖z‖ < (A.ρ:ℝ))
    (hr : Stage.Admissible e Z v (t+z)) (hm : Accepts G u r a₀ c (A.D (t+z)) (Actual.all e Z v (t+z))) :
    A.Evaluation h hs hb hw hE z := by
  intro a ha X w P V hP
  exact (A.stage.paired h hs hb hw hE ha z hz hr w P V hP).add
    (Seam.pair A.expansion A.positive A.law hw A.one z hz' hm ha w P V hP)

theorem forward : ∀ᶠ z in 𝓝 (0:ℝ), A.Evaluation h hs hb hw hE z := by
  have ht : Tendsto (fun z : ℝ => t+z) (𝓝 0) (𝓝 t) := by
    simpa only [Pi.add_apply,id_eq,add_zero] using! ((continuous_const (y := t)).add continuous_id).tendsto (0:ℝ)
  have hρ : ∀ᶠ z in 𝓝 (0:ℝ), ‖z‖ < (A.ρ:ℝ) :=
    (continuous_norm.tendsto (0:ℝ)).eventually
      (gt_mem_nhds (by rw [norm_zero]; exact A.positive))
  filter_upwards [A.stage.small,hρ,ht.eventually A.local_read] with z hz hz' hv
  exact A.paired h hs hb hw hE hz hz' hv.1 hv.2

theorem reverse : A.Evaluation h hs hb hw hE (-t) := by
  apply A.paired h hs hb hw hE A.stage.back
  · rw [norm_neg]; exact A.near
  · rw [add_neg_cancel]
    exact (Stage.admissible e Z v).self_of_nhds
  rw [add_neg_cancel]
  exact A.base

end Full

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
