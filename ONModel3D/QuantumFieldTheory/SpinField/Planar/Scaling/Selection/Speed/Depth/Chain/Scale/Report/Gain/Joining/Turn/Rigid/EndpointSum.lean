module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Sampled

/-! At fixed chain depth turn the two finite sums over input vertices and terminal charges. The contraction uses the same measured endpoint for every site of the original graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid

open Finset Network Network.Flow
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3)
open Calibration.Symmetry
open Acceleration.Start
open Acceleration.Start.Transfer (Values amount)
open Acceleration.Support (Fiber Carrier)
open Shield.Frontier.Letter.Activation.Route.Trace.Component
open Address (report)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {T : Tuning κ}
    {X Y : Finset Site} {u r δ c : ℝ} {a : Wide}
    {w w' : Flow.Family} {R : Rigid} {γ : Group3}
    {J J' : Site → Values} {V V' : Values} {x : Item}
set_option maxHeartbeats 900000
open Contact (drive coefficient)
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {o : F.Tables} {y₀ : G.Tables} {d : ℕ} {η : Wide} {M : Motor F T d o}
    {X₀ : ℝ → Table.Map F.Tone} {Y₀ : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c η o y₀ X₀ Y₀}
    {v : ℝ → Fin d → ℝ} {t : ℝ}
    {p : Fiber G u r X} {p' : Fiber G u r Y}
    {f : Table.Map (Site × Fiber G u r X)} {f' : Table.Map (Site × Fiber G u r Y)}
    (hs : Contact.Setup G T u)

variable (hv : ∀ (i : Contact.Key G d) n j, drive M e v i t (n,j,i.2) =
    v t i.2 * (coefficient M (Contact.move e.ends i.1)).form (Contact.raw F o η X₀ t) (n,j,i.2))
    (hM : Near M (Contact.raw F o η X₀ t))
    (he : (nodes p.val).image (Cube.item γ) = nodes p'.val)
    (hJ : ∀ i ∈ nodes p.val, Covariant (turning γ) G u r X Y
      (net c a f (Address.report G u δ r X i))
      (net c a f' (Address.report G u δ r Y (Cube.item γ i))))

include hs hv hM he hJ in
theorem turn_charge (hc : 1 ≤ c) (n : ℕ) :
    (∑ i : Contact.Key G d, ∑ x ∈ points p.val,
      Address.charge δ T a c i.1 i.2 (drive M e v i t) f p.val n x) =
      polarity γ.2 p.val * (∑ i : Contact.Key G d, ∑ x ∈ points p'.val,
        Address.charge δ T a c i.1 i.2 (drive M e v i t) f' p'.val n x) := by
  have hx : (points p.val).image (Cube.item γ) = points p'.val := by
    have hn : (nodes p.val).image (turning γ).item = nodes p'.val := by rw [turned_item,he]
    simpa only [turned_item] using (turning γ).points_image hn
  rw [sum_comm,sum_comm (s := (univ : Finset (Contact.Key G d))),← hx,
    sum_image (Cube.injective γ).injOn,mul_sum]
  refine sum_congr rfl fun x h₀ => ?_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm,
    sum_comm (s := (univ : Finset (Contact.End G))),mul_sum]
  exact sum_congr rfl fun j _ => turn_key hs hv hM he hJ hc j n h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
