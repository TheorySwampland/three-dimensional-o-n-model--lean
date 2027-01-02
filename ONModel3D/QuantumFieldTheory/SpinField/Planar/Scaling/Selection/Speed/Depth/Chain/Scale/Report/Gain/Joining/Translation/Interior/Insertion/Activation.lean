module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Insertion.Cell

/-! The full price power times the sum of every assigned branch is the original unmarked graph measured by the corresponding active table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Insertion

open Finset Filter Network Network.Flow MeasureTheory
open Shield.Frontier.Letter.Activation.Record (Reading divided continuation)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (tensor)
open scoped Classical Topology

variable {U V W : Type} [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace W]
    {T : Reading W} {θ : Wide} {m n : ℕ} {t : ℝ} {l : Filter ℝ}

set_option maxHeartbeats 800000

open Shield.Frontier.Letter.Activation (Label Record)
open Shield.Frontier.Letter.Activation.Route.Trace
  (State nest measurable_nest forget measurable_forget Kernels record tracked measurable_tracked)
open Shield.Frontier.Letter.Activation.Record
open Shield.Zoom (Columns)
open Acceleration.Support (unit)
open Real (exp)

variable {κ : Type} {F : Frame κ} {η b χ : Wide} {B₀ : ℝ}
    {A I Z : Type} [Fintype A] [MeasurableSpace A] [Nonempty A]
    [Fintype I] [DecidableEq I] [Fintype Z]
    {u r C K : ℝ} (Z₀ : Tilt A) (b₀ : Columns A F u r χ) (z : Z)
    (P : Kernels I Z F u r Z₀.zone η χ B₀ C K)
    {L δ : ℝ} {M X : Finset Site}
    (d : Crops (record P) tracked (Label.start z,∅,unit F u r Z₀.zone))
    (ha : η.val < b.val) (hb : b.val < χ.val)

local notation "bare" => row Z₀ b₀ z P ha hb
local notation "entry₀" => unmarkedGraph Z₀ b₀ z P ha hb

variable {J : Type} [Fintype J] {B : J → Type} [∀ i, MeasurableSpace (B i)]
    {ψ : ∀ i, Label.State I Z F u r X × B i → W}
    {β : ∀ i, Label.State I Z F u r X × B i → ℝ}
    (hψ : ∀ i, Measurable (ψ i)) (hβ : ∀ i, Measurable (β i))
    (h₁ : ∀ i z, |β i z| ≤ 1)
    {v : ∀ i, ℝ → N (B i)} {f : ℝ → Table.Map W}
    {y : ℝ → ℂ}

local notation "slot₀" => slot Z₀ b₀ z P ha hb
local notation "live" => table hψ hβ h₁ v f

include d in
theorem activation (hf : AnalyticAt ℝ f 0)
    (hT : ∀ j, T θ j = Arc.coeff 0 f j)
    (hℓ : l ≤ 𝓝 0) (hm : M ⊆ Z₀.zone) (ht : Z₀.Disk δ L) (hx : X ⊆ Z₀.zone)
    (hy : ∀ᶠ t : ℝ in l, y t = divided T θ
      (fun j => batch hψ hβ h₁ (fun i => v i t) (slot₀ t M X j)) X.card t) :
    ∀ᶠ t : ℝ in l, (t:ℂ)^X.card * y t =
      ↑(N.eval _ (entry₀ M t X) (outside Z₀.zone (live t))) := by
  have hs := (row_near Z₀ b₀ z P d ha hb hm ht).filter_mono hℓ
  have hh := table_real hψ hβ h₁ hf hT hℓ
    (m := X.card) (x := fun t j => slot₀ t M X j)
    (.of_forall fun _ _ hj => slot_order Z₀ b₀ z P ha hb hm hj)
    (hs.mono fun _ hh => slot_summable Z₀ b₀ z P ha hb (hh _ hx)) hy
  filter_upwards [hs,hh] with t hs' he
  rw [he,slot_sum Z₀ b₀ z P ha hb (hs' X hx),N.eval_reindex]
  rfl

theorem empty_graph (d : Crops (record P) tracked (Label.start z,∅,unit F u r Z₀.zone))
    (hm : M ⊆ Z₀.zone) (t : ℝ) :
    entry₀ M t ∅ = vacuum b (Shield.Frontier.Letter.Activation.Route.Body.initial I z F u r Z₀.zone) := by
  rw [unmarkedGraph,tsum_eq_single 0]
  · rw [row,inactive Z₀ b₀ z P d ha hb hm t,ite_eq_left rfl,pow_zero,one_smul,
      vacuum,map_smul,N.reindex_dirac]
    rfl
  intro j hj
  rw [row,inactive Z₀ b₀ z P d ha hb hm t,ite_eq_right hj,smul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Insertion
end
