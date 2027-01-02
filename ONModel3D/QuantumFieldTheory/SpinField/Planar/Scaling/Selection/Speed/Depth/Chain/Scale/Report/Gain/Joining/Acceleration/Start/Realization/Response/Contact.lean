module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response.Endpoint

/-! Separate the raw halo and the two families of signed counterterms before taking an arc jet. -/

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

open Start.Contact (End sign coefficient output)
open Joint.Density (paid)
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    (Z : Motor F T d o) (ha : Ample F T F.bound) (hf : Fit F)
local notation "H" => F.halo T Z.density Z.density_weight Z.zeroth Z.zeroth_weight
local notation "K₀" => F.contactTerm T Z.dual Z.dual_weight H Z.near
  Z.near_weight Z.zeroth Z.first Z.zeroth_weight Z.first_weight
local notation "U" => Z.soft.form

open Start.Contact (End)

include ha in
theorem contact_form (Q : Values) (v : Fin d → ℝ) (p : Rooted) :
    ∑ i, v i * Z.touch.form Q (p,i) =
      (∑ i, v i * (H).form Q (p,i)) * U Q () +
        ∑ b : End F, ∑ i, v i * (K₀ (some b)).form Q (p,i) * U Q () := by
  have h₁ (i : Fin d) : Z.touch.form Q (p,i) =
      ((K₀ none).form Q (p,i) + ∑ b : End F, (K₀ (some b)).form Q (p,i)) * U Q () := by
    change (∑ b : Option (End F), (K₀ b).form Q (p,i)) * U Q () = _
    rw [Fintype.sum_option]
  have h₂ (i : Fin d) : (K₀ none).form Q (p,i) = (H).form Q (p,i) := by
    rw [Frame.contactTerm,paid Q _ _ _ _ _ (Room.same_weight (F.rest d)
      (m := fun _ => 1) (p := (p,i)) (abs_one.trans_le ha.bounds.one)),one_mul]
  simp only [h₁,h₂,add_mul,mul_add,sum_add_distrib,sum_mul,mul_sum,← mul_assoc]
  exact congrArg (_ + ·) sum_comm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response
end
