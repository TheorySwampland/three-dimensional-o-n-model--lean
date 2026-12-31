module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Inspection

/-! A single zero-layer convergence and the actual finite order imply the
limit of every two-layer record. The distance between the layers stays
fixed only while taking the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth

open Finset Filter Reference Carrier
open Joining.Shield.Frontier (Ordered)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extent combine group)
open Carrier.Balance (batch weave tape tape_mean)
open scoped Classical Topology

variable {B : Type} [Fintype B] {m i k N : ℕ}

variable {ι : Type} {l : Filter ι} {e : ι → Experiment B m} {K : ℕ → Word B m → Law B}

theorem Prepared.pair_limit (h : Prepared l e K)
    {Q : Law (Word (Word B (extent m k)) N)}
    (hq : Converges l e (fun j => first (e j).read i m k N) Q) :
    Converges l e (fun j => (e j).ends i k N) (tape Q (stack K i k)) := by
  intro g hg
  rw [tape_mean]
  refine (hq.moving (f := fun j x => (update (e j).rules i k x).mean
    (fun z => g (weave x z))) (fun x => h.test_limit i k x _)).congr' ?_
  filter_upwards [h.ready i k N] with j hj
  exact ((e j).mean hj g hg).symm

open Meet.Reading (Hilbert)
open Meet.Terminal (rule)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open History (Stage)
open Carrier.Balance (Book)
open Joining.Projection (Bounds Adjoint)
open Recovery.Letter.Restart.Symmetry (Group3)
open Tier (Slim Respects)
open Real (exp)


open Joining.Projection (historyLaw costAt)
open Meet.Taylor (table)

variable [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {U : Type} [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {a : Bounds} {r : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Book (Word B m) U} {s : List (Stage (Word B m × U))}
    {t : Carrier.Balance.Track B r J b G} {β : Group3 →* Equiv.Perm B}
    {x : Passage.Process β a t s} {L₀ : ℕ} {d D : ℝ}

def Actual (x : Passage.Process β a t s) (l : Filter ι) (e : ι → Experiment B m) : Prop :=
  Prepared l e (fun i => rule (x.interior i) 0) ∧
    ∀ N, Converges l e (fun j => (e j).view 0 N) (table (x.law 0) (x.strict 0) (box N))

omit [Nonempty B] in
theorem Prepared.layer_limit {q : ℕ → Letters B} {hq : ∀ i S y, 0 < entries (q i) S y}
    (h : Prepared l e K) (hr : ∀ i, Tile.Reports (hq i) (hq (i+1)) (K i))
    (hv : ∀ N, Converges l e (fun j => (e j).view 0 N) (table (q 0) (hq 0) (box N))) (i N : ℕ) :
    Converges l e (fun j => (e j).view i N) (table (q i) (hq i) (box N)) := by
  induction i generalizing N with
  | zero => exact hv N
  | succ i ih =>
    have hf := (ih (combine N m)).image (Balance.block_image _ (hq i) m N)
    have ht := h.pair_limit (i := i) (k := 0) (N := N) hf
    have hT := Balance.tape_second (Balance.blockTable _ (hq i) m N) (K i)
    rw [hr i N] at hT
    exact ht.image hT

theorem Actual.layer_limit (h : Actual x l e) (i N : ℕ) :
    Converges l e (fun j => (e j).view i N) (table (x.law i) (x.strict i) (box N)) :=
  h.1.layer_limit (hq := x.strict) (fun i => (x.fit i).reports) h.2 i N

theorem Actual.history (h : Actual x l e) (i k N : ℕ) :
    Converges l e (fun j => (e j).ends i k N)
      (historyLaw (x.strict i) (kernel x i k) N) := by
  have hf := (h.layer_limit i (combine N (extent m k))).image
    (Balance.block_image _ (x.strict i) (extent m k) N)
  exact h.1.pair_limit (i := i) (k := k) (N := N) hf

theorem Actual.inspected [l.NeBot] (h : Actual x l e)
    (ha : ∀ i k : ℕ, ∀ {w n N : ℕ}, n ≤ N → 2*w+32 ≤ n → L₀ ≤ n-4 →
      ∀ᶠ j in l, ∃ P : Ports (e j).State,
        Deep (e j).mass P 0 w (n-4) (costAt d D (n-4)) ∧
          P.Projects (Joining.Shield.coarse Prod.snd) ((e j).ends i k N)) :
    Inspected x L₀ d D :=
  fun i k _ _ _ hn hw hl => (h.history i k _).deep (ha i k hn hw hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth
end
