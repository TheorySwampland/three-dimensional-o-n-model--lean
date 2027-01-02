module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Sparse.Status

/-! At each visit the one-sided determinant estimate is valid on the reported triple and its three measured marginals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer

open Critical Reference Finset PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple outcome density stage Consistent outcome_nonneg average)
open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Trace (Post Near Path Support advance)
open Magnetic.Word.Toll (evaluate)
open Magnetic.Word.Observation (scalar record Charge Budget)
open Meet.Reading (project)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {m B j n : ℕ} {K : Channel (width m) A} {S T : Finset Site} {i : ℤ}
    {F : Kernel (↥S → A) I} {G : Kernel (↥T → A) J}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s s' k : ℕ} {x x' : X}
    {M ε η α δ H : ℝ} {d N : ℕ}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {z z' : ℤ → Letters A}

variable {a : Cluster.Cell} {h : ℕ} {hs : K.support (a.rim h) ⊆ S}
    {G₀ : Kernel ((↥S → A) × (↥(a.rim h) → A)) J}

local notation "D₀" => Track.report (K := K) (a := a) (h := h) hs
local notation "L₀" => F.along Prod.fst
local notation "Q" => triple D₀ L₀ G₀
local notation "E" => add D₀ L₀
local notation "P" => add D₀ G₀

omit [Nonempty A] [MeasurableSingletonClass A] in
set_option maxHeartbeats 1300000 in
theorem Status.bound (v : Status K z U s j k d N B M)
    (hb : Budget α M δ H ε (Collar.base j^N) k d) (hx : ‖x‖ ≤ 1) (hy : ‖α • x‖ ≤ 1)
    (hS : Support B j i S) (hr : Track.Room B j a h S)
    (hf : Track.Sides m a h F G₀) (hd : Near B j D₀) (he : Near B j E)
    (hp : ∀ y, 0 < outcome (z i) D₀ y)
    (prior : Trace.Path K B j n i P) (hn : n+1 ≤ j^B) :
    Switch.Bound (record L₀ G₀ hp) (scalar Q U s i (α • x) k)
      (scalar D₀ U s i (α • x) k) (scalar E U s i (α • x) k)
      (scalar P U s i (α • x) k) d M δ := by
  have hall := Trace.Path.read hs G₀ hS hr hf hd he prior
  exact Observation.bound (v.reads i S) hb.pos hb.small hp hb.mass
    (v.price _ hn i _ hall x hx)
    (v.price 0 (Nat.zero_le _) i _ (.start hS hd) x hx)
    (v.price 0 (Nat.zero_le _) i _ (.start hS he) x hx)
    (v.price n (by omega) i _ prior x hx) hb.rare hb.triangle (fun r hr' => by
      simpa only [pow_one] using v.determinant r hr' i hS.1 _ hy a h S hr hs F G₀ hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer
end
