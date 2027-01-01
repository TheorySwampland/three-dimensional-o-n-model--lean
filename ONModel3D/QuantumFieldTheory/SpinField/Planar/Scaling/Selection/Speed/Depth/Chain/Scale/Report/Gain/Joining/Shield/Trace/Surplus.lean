module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Outside

/-! Selecting the first exit in a bulk integral is exactly the integral over the missing cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark)
open scoped Classical

variable {κ I Z : Type} {F : Frame κ} {u r B C K : ℝ}
    {X V W : Finset Site} {η θ a d : Wide}

open Acceleration.Start.Transfer
open Network.Volume (Space)
open Acceleration.Start.Local (region site region_measurable)
open scoped NNReal

variable {hv : X ⊆ V} {hw : X ⊆ W}
    {T : Tuning κ} {b t : ℝ} {E : Set (Flow.Family × Space)}
    {x : ℝ → Kernel} {s : ℝ≥0}

variable (hb : Bulk.Size F u r b) (hE : MeasurableSet E) (e : Bulk.Expansion x K s t)
    (hs : 0 < s) (h : ∀ y, Bulk.Law F T u r b η (x y))
    (hθ : η.val < θ.val) (hK : 1 ≤ K)

theorem surplus (_hv : X ⊆ V) (ha : η.val ≤ a.val) (j : ℕ) (w : Fiber F u r V)
    (f g : Table.Map (Site × Fiber F u r V))
    (he : ∀ z, z.1 ∈ V → f z = if z.1 ∈ X then 0 else g z) :
    N.eval _ ((Bulk.bare hb hE e hs h hθ hK V).run a j w) f =
      N.eval _ ((Bulk.bare hb (measured r (V \ X) hE) e hs h hθ hK V).run a j w) g := by
  rw [Bulk.kernel_eval hb hE e hs h hθ hK ha,
    Bulk.kernel_eval hb (measured r (V \ X) hE) e hs h hθ hK ha]
  refine setIntegral_congr_fun (region_measurable ..) fun y hy => ?_
  have hz : site r y ∈ V := hy
  rw [cropped]
  by_cases hh : site r y ∈ X
  · have hn : y ∉ region r (V \ X) := fun ht => (mem_sdiff.mp ht).2 hh
    have ht : Shell.test f (site r y) = 0 := by
      refine Table.ext fun v => ?_
      rw [Shell.test,N.pre_apply,he _ hz]
      exact ite_eq_left hh
    rw [Set.indicator_of_notMem hn,zero_mul,Bulk.placed,ht,map_zero]
    change _ * (0:ℝ) = _
    rw [mul_zero]
  have hp : y ∈ region r (V \ X) := mem_sdiff.mpr ⟨hz,hh⟩
  have ht : Shell.test f (site r y) = Shell.test g (site r y) := by
    refine Table.ext fun v => ?_
    rw [Shell.test,Shell.test,N.pre_apply,N.pre_apply,he _ hz]
    exact ite_eq_right hh
  rw [Set.indicator_of_mem hp,Bulk.placed,Bulk.placed,ht]

theorem surplus_visit (hv : X ⊆ V) (ha : η.val ≤ a.val) (j : ℕ)
    (w : State I Z F u r X) (l : Label I Z) (f : Table.Map (State I Z F u r V)) :
    N.eval _ (lift l ((Bulk.bare hb hE e hs h hθ hK V).visit a j (nest hv w).2))
        (discard X f) =
      N.eval _ (lift l ((Bulk.bare hb (measured r (V \ X) hE) e hs h hθ hK V).visit a j
        (nest hv w).2)) f := by
  simp only [lift,Bare.visit,N.eval_reindex]
  exact surplus hb hE e hs h hθ hK hv ha j _ _ _
    (inspect_discard hv (S := w.2.1 ∩ X) inter_subset_right l f)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
