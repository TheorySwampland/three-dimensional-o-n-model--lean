module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Empty
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Ordinary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Join

/-! The mark correction depends only on the input graph, so cutting the new bulk region keeps every mark on its old leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Route.Trace

open Network Network.Flow Network.Flow.Room MeasureTheory
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
open Acceleration.Start
open scoped NNReal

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


variable {X Y : Finset Site} {D : Set (Flow.Family × Network.Volume.Space)}

open Acceleration.Start.Local (budget)
variable (R : Decision I) {C : ℝ} {τ : ℝ≥0} (E : Z → I → Input G T u r b a₀ C τ t)
    (hC : 1 ≤ C) (hτ : 0 < τ)

theorem seam_cost (X Y : Finset Site) :
    Small Y (Seam.bare A.expansion A.positive A.law hw A.one X) := by
  intro a j w
  let L := Seam.law_coeff A.expansion A.positive A.law j
  change ‖∑ m ∈ markSet w.val, Seam.register L (Shell.adjust a₀ a) m w‖ ≤ _
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => m₁^(j+1))
    fun i _ => (Seam.register_bound L _ i w).trans (A.expansion.bound j)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Seam.budget ..)
    (pow_nonneg (zero_le_one.trans A.one) _)

theorem seam_silent (X : Finset Site) :
    SilentAt (Seam.bare A.expansion A.positive A.law hw A.one X) := by
  intro a _ _ j w hw'
  have he : markSet w.val = ∅ := by
    apply eq_empty_of_forall_notMem
    intro m hm
    obtain ⟨i,_,_⟩ := mem_biUnion.mp hm
    have : i.val < w.val.1 := i.isLt
    omega
  change Seam.total (Seam.law_coeff A.expansion A.positive A.law j) (Shell.adjust a₀ a) w = _
  rw [Seam.total,he,sum_empty]

theorem full_agree (hD : MeasurableSet D) :
    EqualOn Y (A.bare h hs hb hw hD X) (A.bare h hs hb hw (measured r Y hD) X) := by
  intro a ha hd i w f hf
  simp only [Seam.Full.bare,Precision.Seed.Bare.add,map_add,_root_.add_apply]
  rw [stage_agree A.stage h hs hb hw hD a ha hd i w f hf]

theorem full_cost (hD : MeasurableSet D) (hYX : Y ⊆ X) :
    Small Y (A.bare h hs hb hw (measured r Y hD) X) :=
  (stage_cost A.stage h hs hb hw hD hYX).add (seam_cost A hw X Y)

end Activation.Route.Trace

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
