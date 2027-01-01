module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Transfer

/-! A reading identified coefficient by coefficient on the completed chart has unit vacuum. Equality on the empty configuration is used only after the chart has been identified. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension

open Filter Metric Finset
open scoped Classical Topology

variable {r s : ℝ} {z : ℂ} {x : ℝ}

open Network Network.Flow Network.Flow.Mark
open Scaling.Selection.Letter.Period.Magnetic.Print (change)

variable {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables} {t : Grade.Gain F o}
    {η : Wide} {Y : ℝ → Table.Map F.Tone} {D : ℝ → ((κ → ℝ) →L[ℝ] κ → ℝ)}
    {δ : ℝ → ℝ} {Δ : ℝ}

open Spherical Spherical.Mixed Spherical.Mixed.Terminal
open Scaling.Selection.Letter.Period.Magnetic.Print (Aligned)
open Critical (Spacing)

variable {b : Book κ} {C A : ℝ} {ι : Type*} {ℓ : Filter ι} [ℓ.NeBot] {u : ι → ℝ}
    {v w : Atlas.Space}

local notation "S" => Grade.Sample t b η C A Δ

open Spherical.Mixed.Pocket
open Spherical.Mixed.Magnetic (base mark mark_pos slope height scalar_le bound bound_one width)

local notation "K₀" => width F b
local notation "H₀" => bound F Δ
local notation "A₀" => mark t η
local notation "C₀" => base t η
local notation "P₀" => height (sheetBound t η (Y 0)) η
local notation "D₀" => slope F η

open Spherical.Projection.Registration (Model)

local notation "M₀" => allowance b (bound F Δ * base t η) (matrixBound (D 0))

variable {m : Model F}

variable {I Z : Type} {n : ℕ} {a : Wide}

open Route.Trace.Chart (Room Budget localFactor)
open Calibration.High.Interpret (Stamp)

variable {G : Frame κ} {g : G.Tables} {μ θ : Wide} {u₀ q c γ : ℝ}
    {hr : Slot.Room G u₀ μ γ} {X : Finset Site} {j : ℕ}
    {R : ℝ → Table.Map (State I Z m n)} {y : ℝ → Table.Map G.Tone}

open Scaling.Selection.Letter.Period.Magnetic (N)
open Residue (Expands)
open Real (exp)

variable {W : Type} [MeasurableSpace W] {f : ℝ → Table.Map W} {L : Reading W}

theorem sums (hf : AnalyticAt ℝ f 0) (hl : ∀ j, L a j = Arc.coeff 0 f j) :
    ∀ᶠ x : ℝ in 𝓝 0, ∀ v : N W, continuation L a v x = ↑(N.eval _ v (f x)) := by
  filter_upwards [expands hf] with t ht v
  rw [continuation_real]
  refine congrArg Complex.ofReal ?_
  have hs := ht.mapL (N.eval _ v)
  rw [zero_add] at hs
  refine Eq.trans ?_ hs.tsum_eq
  refine tsum_congr fun j => ?_
  rw [hl,map_smul,smul_eq_mul,mul_comm]

theorem unit_series (hf : AnalyticAt ℝ f 0) (hl : ∀ j, L a j = Arc.coeff 0 f j)
    (w : W) (hw : ∀ᶠ x in 𝓝 (0:ℝ), exp a.val * f x w = 1) (s : ℝ) :
    series L a (Record.vacuum a w) s = 1 := by
  have hx := (expands hf).map (N.eval _ (Record.vacuum a w))
  have hc : Expands (fun _ : ℝ => (1:ℝ)) (fun i => if i = 0 then 1 else 0) := by
    refine .of_forall fun z => (hasSum_ite_eq (0:ℕ) (1:ℝ)).congr_fun fun i => ?_
    by_cases hi : i = 0 <;> simp [hi]
  have he : ∀ᶠ z : ℝ in 𝓝 0, N.eval _ (Record.vacuum a w) (f (0+z)) = 1 := by
    simpa only [zero_add,Record.vacuum,map_smul,_root_.smul_apply,N.eval_dirac,
      smul_eq_mul] using hw
  have hv (k : ℕ) : N.eval W (Record.vacuum a w) (L a k) = if k = 0 then 1 else 0 := by
    rw [hl]
    exact congrFun (hx.unique hc he) k
  rw [series,tsum_eq_single 0]
  · simp [hv]
  intro k hk
  simp [hv,hk]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension
end
