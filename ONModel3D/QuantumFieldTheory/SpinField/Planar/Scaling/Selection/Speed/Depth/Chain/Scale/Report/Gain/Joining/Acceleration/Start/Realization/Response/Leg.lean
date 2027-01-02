module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response.Touch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Raw

/-! Sum the signed endpoint corrections and the local halo in point order at every real parameter. -/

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
local notation "R" => raw F o η x
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {W : Values} (S : F.Solvable ι T d o W)
    (v : ℝ → Fin d → ℝ) (hp : G.protect = F.protect)
    {K u r b : ℝ} {X : Finset Site}
    (h : Ample G T K) (hs : Start.Contact.Setup G T u)
local notation "V" => column e S v
local notation "D" => matrix e S
local notation "L" => sampled (shrink S) η x
open Transfer.Shell (Root)
open Transfer.RealArc (shell)
open Start.Contact (Key exterior)
variable [Nonempty κ] (ha : Ample F T F.bound) (hf : Fit F) (ht : Slot.Placement F (1/3))
local notation "O" => (fun τ => Transfer.Shell.raw G T (R τ) (R τ) (V τ) (D τ) (L τ)
  (sampled (shell S) η x τ))
local notation "tip₀" => (fun τ p (k : Key G d) => Seam.Tip.response T (Prod.fst k) (Prod.snd k)
  (Start.Contact.drive S.motor e v k τ) (R τ) p)

open Joint.Density (tipAt pointSet indexed)
variable (w : Fiber G u r X) (a : Wide)
local notation "R₂" => (fun m => (a,m,w.val))
local notation "P₀" => (fun τ (k : Key G d) =>
  exterior S.motor (R τ) (fun _ => R τ) (v τ) (Start.Contact.move e.ends (Prod.fst k)) (Prod.snd k)
    (fun m => Transfer.Shell.mark m w) w.val)
local notation "H" => F.halo T S.motor.density S.motor.density_weight S.motor.zeroth S.motor.zeroth_weight
local notation "K₀" => F.contactTerm T S.motor.dual S.motor.dual_weight H S.motor.near
  S.motor.near_weight S.motor.zeroth S.motor.first S.motor.zeroth_weight S.motor.first_weight
local notation "U" => S.motor.soft.form

include ha hf

theorem leg_sums :
    ∀ᶠ τ in 𝓝 (0:ℝ), ∀ k : Key G d, P₀ τ k = ∑ m : pointSet w.val,
      v τ k.2 * (K₀ (some (Start.Contact.move e.ends k.1))).form (R τ) (tipAt w.val m.val,k.2) *
        U (R τ) () := by
  filter_upwards [endpoint e S.motor ha hf] with τ h₁ k
  rw [exterior]
  have h₂ := hasSum_sum (s := univ) (fun m (_ : m ∈ (univ : Finset (pointSet w.val))) =>
    h₁ (tipAt w.val m.val) (Start.Contact.move e.ends (Prod.fst k)) (Prod.snd k) (v τ k.2))
  refine (h₂.congr_fun fun n => ?_).tsum_eq
  rw [← sum_filter,show (range w.val.1).filter (IsPoint w.val) = pointSet w.val from rfl,← sum_attach (pointSet w.val)]
  rfl

theorem all_legs :
    ∀ᶠ τ in 𝓝 (0:ℝ), ∑ k, P₀ τ k = ∑ m : pointSet w.val, ∑ k : Key G d,
      tip₀ τ (R₂ m.val) k := by
  filter_upwards [leg_sums e S v ha hf w,single_tip e S.motor v ha hf] with τ h₁ h₂
  simp only [h₁,h₂]
  exact sum_comm

include hp h hs ht in
theorem touches :
    ∀ᶠ τ in 𝓝 (0:ℝ),
      ∑ k, P₀ τ k + (∑ m ∈ range w.val.1, if IsPoint w.val m then O τ (R₂ m) else 0) =
        ∑ m : pointSet w.val, ∑ i, v τ i * S.motor.touch.form (R τ) (tipAt w.val m.val,i) := by
  filter_upwards [all_legs e S v ha hf w a,touch (r := r) e S v hp h hs ha hf ht]
    with τ h₁ h₂
  rw [h₁,add_comm,← sum_filter]
  have he : ∑ m ∈ pointSet w.val, O τ (R₂ m) = ∑ m : pointSet w.val, O τ (R₂ m.val) :=
    (sum_attach _ _).symm
  rw [show (range w.val.1).filter (IsPoint w.val) = pointSet w.val from rfl,he,← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  exact h₂ (p := R₂ m.val) w.property (indexed.mp m.property)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response
end
