module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Bulk

/-! Split the actual signed volume kernel by its reported site. The equality is taken before any summation over histories. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Region

open Network Network.Flow Finset MeasureTheory
open Network.Flow.Mark.Tree (nodes mem_nodes)
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start
open Acceleration.Start.Local (site region cap)
open Acceleration.Start.Transfer.Bulk (Size)
open Network.Volume (Space)
open Stress.Fixed.Construction.Mesh.Root (embed)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ}
    {u r b d K : ℝ} {X Y U : Finset Site}
    {w z v : Flow.Family} {i : Item} {y : Space}

open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start.Transfer
open scoped NNReal

variable {B : ℝ → Kernel} {η θ a : Wide} {s : ℝ≥0} {t : ℝ}
    {D : Set (Flow.Family × Space)} {P Q : Table.Map (Site × Fiber F u r U)}

def flag (X : Finset Site) (p : Site × Fiber F u r U) : ℝ := if p.1 ∈ X then 1 else 0

theorem flag_meas (X : Finset Site) :
    Measurable (flag (F := F) (u := u) (r := r) (U := U) X) :=
  (measurable_of_countable (fun x : Site => if x ∈ X then (1:ℝ) else 0)).comp measurable_fst

theorem flag_bound (X : Finset Site) (p : Site × Fiber F u r U) : |flag X p| ≤ 1 := by
  unfold flag
  split <;> simp

def cut (X : Finset Site) (P : Table.Map (Site × Fiber F u r U)) :=
  N.pull id (flag X) measurable_id (flag_meas X) zero_le_one (flag_bound X) P

theorem cut_apply (X : Finset Site) (P : Table.Map (Site × Fiber F u r U))
    (p : Site × Fiber F u r U) : cut X P p = if p.1 ∈ X then P p else 0 := by
  rw [cut,N.pull_apply,id_eq,flag]
  split
  · exact one_mul _
  exact zero_mul _

variable (hb : Size F u r b) (hD : MeasurableSet D) (e : Bulk.Expansion B K s t)
    (hs : 0 < s) (h : ∀ y, Bulk.Law F T u r b η (B y))
    (hw : η.val < θ.val) (hK : 1 ≤ K)

theorem restrict (ha : η.val ≤ a.val) (n : ℕ) (w : Fiber F u r U)
    (hf : ∀ p, p.1 ∈ U → Q p = if p.1 ∈ X then P p else 0) :
    N.eval _ ((Bulk.bare hb hD e hs h hw hK U).run a n w) Q =
      N.eval _ ((Bulk.bare hb (measured r X hD) e hs h hw hK U).run a n w) P := by
  rw [Bulk.kernel_eval hb hD e hs h hw hK ha,
    Bulk.kernel_eval hb (measured r X hD) e hs h hw hK ha]
  refine setIntegral_congr_fun (Local.region_measurable ..) fun y hy => ?_
  rw [cropped]
  by_cases hm : y ∈ region r X
  · have he : Shell.test Q (site r y) = Shell.test P (site r y) := by
      refine Table.ext fun v => ?_
      rw [Shell.test,Shell.test,N.pre_apply,N.pre_apply,
        hf (Shell.target F u r U (site r y) v) hy]
      exact ite_eq_left (show (Shell.target F u r U (site r y) v).1 ∈ X from hm)
    rw [Set.indicator_of_mem hm,Bulk.placed,Bulk.placed,he]
  have he : Shell.test Q (site r y) = 0 := by
    refine Table.ext fun v => ?_
    rw [Shell.test,N.pre_apply,hf (Shell.target F u r U (site r y) v) hy]
    exact ite_eq_right (show (Shell.target F u r U (site r y) v).1 ∉ X from hm)
  rw [Set.indicator_of_notMem hm,zero_mul,Bulk.placed,he,map_zero]
  exact mul_zero _

theorem partition (ha : η.val ≤ a.val) (n : ℕ) (w : Fiber F u r U)
    (P : Table.Map (Site × Fiber F u r U)) (hu : ∀ x ∈ U, x ∈ X ↔ x ∉ Y) :
    N.eval _ ((Bulk.bare hb hD e hs h hw hK U).run a n w) P =
      N.eval _ ((Bulk.bare hb (measured r X hD) e hs h hw hK U).run a n w) P +
      N.eval _ ((Bulk.bare hb (measured r Y hD) e hs h hw hK U).run a n w) P := by
  have he (p : Site × Fiber F u r U) (hp : p.1 ∈ U) :
      (P-cut X P) p = if p.1 ∈ Y then P p else 0 := by
    change Table.eval p (P-cut X P) = _
    rw [map_sub,Table.eval_apply,Table.eval_apply,cut_apply]
    by_cases hy : p.1 ∈ Y
    · simp [hy,mt (hu _ hp).mp (not_not_intro hy)]
    simp [hy,(hu _ hp).mpr hy]
  rw [← restrict hb hD e hs h hw hK ha n w (P := P) (Q := cut X P)
      (fun p _ => cut_apply X P p),← restrict hb hD e hs h hw hK ha n w he,
    ← map_add,add_comm (cut X P),sub_add_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Region
end
