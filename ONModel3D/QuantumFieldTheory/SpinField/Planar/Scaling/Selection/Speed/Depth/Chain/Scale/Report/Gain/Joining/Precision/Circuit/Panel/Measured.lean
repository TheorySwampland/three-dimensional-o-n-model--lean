module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Panel.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Panel.Install

/-! Choose the true external measurement once on each support and keep it fixed across all depths and all terminal radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Panel

open Filter Acceleration
open Acceleration.Euclidean (Program Inputs BlockDepth)
open scoped Topology Classical ENNReal NNReal
open Network Network.Flow
open Network.Eliminate (low)
open Calibration.High (Supply)
open Precision.Count (Connected)
open Acceleration.Menu (Column Signal)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u r H δ q C T σ P D : ℝ}
    [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    {M a m n j i b k : ℕ} {A : Type} [Fintype A]
    {X₀ : Supply κ Q Δ p d u η}
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    {z : Column X₀ s h hw r m j i b k C T}
    {g : Acceleration.Cluster.Scheme X₀.F u r H δ m a}
    {o : Program X₀.F r H δ η θ C}
    {hp : Acceleration.Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q}
    {curve : ℝ → Table.Map X₀.F.Tone}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1400000

open Acceleration (stop full)
open Turn.Draw.Local (Panel)
open Precision.Seed (Rows Small along)
open Precision.Seed.Bare (Rooted)
open Acceleration.Support (Space)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)

variable (Y : Panel X₀ z g o hp curve M P D) (c : Inputs o)
    {K K₁ K₂ t Λ : ℝ} (I : Rooted X₀.F (r*(1/2+δ)) r H η θ K)
    (J : A → low Q Δ p →L[ℝ] Space X₀.F (r/2) r {0})
    (U W : A → Space X₀.F (r/2) r {0})

local notation "S₀" => Euclidean.source X₀ z g
local notation "L₀" => Precision.Seed.allowance θ (K₁+K₂)
local notation "B₀" => Start.factor o.base.bound (θ.val-η.val)
local notation "Z₀" => Precision.Seed.budget A B₀ (max 1 Y.costBound)
local notation "R₀" => (((width m:ℝ)^M)⁻¹)
local notation "F₀" => I.entries C L₀ S₀ J U W t
local notation "V₀" => (fun N k => Y.vector (stop N) t (c,some (boxes m N k 0)))
local notation "X₁" => (fun N k i => Bundle.prepare X₀ r n curve t
  (Y.array (stop N) t (c,some (boxes m N k 0)) i))
local notation "E₀" => (fun N k i => labels H (boxes m N k i))
local notation "M₀" => (fun N k i => boxes m N k (i+1))
open Letter.Period.Magnetic.Report (zone)
open Calibration
open Parent (Length Entries)
open Gap.Broad (Buffer Solution)
open Slot (Mass)
variable {γ t₀ J₀ K₃ G ε : ℝ} (l : Length X₀.F u r δ)
    {Z : A → Mass X₀.F u}
    {K₀ : Reference.Channel (width m) A} {hc : Meet.Mixing.Interior K₀}
    {b₀ : Buffer X₀.F m u (Length.width X₀.F δ) t₀}
    (y : Gap.Broad.Solution b₀ X₀.h (X₀.F.put X₀.o η.width (curve t)) Z hc J₀ (Parent.fraction l η * (((width m:ℝ)^M)⁻¹)))
    (p₀ : Law A) (pad : A) (cap : Experiment.Capacity hc J₀ ε G)

local notation "A₀" => (‖X₀.m.lift n‖ + 1)
local notation "A₁" => bound X₀.F η r K₃ (Circuit.allowance l η A J₀) A₀ a m
local notation "D₀" => Parent.ceiling X₀.F η r (zone m t₀) K₃ a
local notation "W₀" => Fast.charge Z₀ D₀ (A₀*Y.costBound) R₀
local notation "d₀" => (fun N k => stage g l y p₀ pad cap q (F₀ (V₀ N k)) (X₁ N k)
  (E₀ N k) (M₀ N k) N)

variable {w : Lag.Collar X₀.F u r (r*δ/10) a}
    (hd : BlockDepth X₀ w M m n C P D)
    (hbudget : Cluster.Budget (Register.constant m H)
      (bound X₀.F η r K₃ (Circuit.allowance l η A J₀) (‖X₀.m.lift n‖ + 1) a m) ((((width m:ℝ)^M)⁻¹)/4) q)
    (hZ : Precision.Activity.size Z ≤ K₃)
    (hs : SmallAt Y l K₃ t₀ ε t)
    (hi : o.path c t = I.system C (Precision.Seed.allowance θ (K₁+K₂)) g.geometry.positive.le)
    (hr : Precision.Seed.Rows (Euclidean.source X₀ z g) (along J) (fun _ => U) (fun _ => W) K₁ K₂ t)


open Letter.Period.Magnetic
open Meet.Terminal (rule)
open Exterior (Reading)
open Transmit (Update)
variable {ρ : ℝ} {gap : High.Supply.Gap ρ Q Δ d} {j₀ : ℕ}
    {sig : High.Interpret.Stamp X₀.h X₀.m.a X₀.o (curve t)}
    (hobs : X₀.Observed gap j₀ (curve t) sig)

local notation "o₀" => X₀.F.put X₀.o η.width (curve t)
local notation "K₀'" => rule hc 0
local notation "v₀" => r*(1/2+δ)
local notation "d₁" => (fun N k i => corrected l y p₀ (d₀ N k i) cap)
variable (ht : 0 ≤ t₀) (ht' : t₀ < 1/2)
    (hK : Carrier.Spin.Central m (Gap.Local.border m t₀) (rule hc))
    (hu : ∑ a, Z a = Report.vacuum X₀.F u η)
    (hstat : Ordinary.Stationary X₀.h b₀.b Z pad (rule hc 0)
      (X₀.F.put X₀.o η.width (curve t)))

abbrev Reader {κ : Type} (F : Frame κ) (v r : ℝ) :=
  ∀ X : Finset Site, Space F v r X →L[ℝ] ℝ

include hd hbudget hZ hs hi hr hobs ht ht' hK hu hstat

theorem measured :
    ∃ T : Reader X₀.F (v₀) r, (∀ X, Reading η o₀ Placement.empty (T X)) ∧
      ∀ N R ℓ, ℓ < N →
        Update g l X₀.h b₀.b (d₀ N R ℓ) (d₀ N R (ℓ+1)) Z pad (d₁ N R ℓ)
          K₀' (boxes m N R ℓ) (boxes m N R (ℓ+1))
          (T (boxes m N R ℓ)) (T (boxes m N R (ℓ+1))) (o := o₀) := by
  have he (X : Finset Site) : Exterior.Separation X₀.F (v₀) r X Placement.empty :=
    ⟨⟨fun {i} => Fin.elim0 i,fun i => Fin.elim0 i⟩,fun _ _ i => Fin.elim0 i⟩
  have hbase := Gap.invariant sig hobs.magnetic.similar
  choose T hT using fun X => Exterior.realizes X₀.h (g.room.trans_lt g.small) (he X) hbase
  exact ⟨T,hT,fun N R _ hℓ => update Y c I J U W l y p₀ pad cap hd hbudget hZ hs hi hr
    hobs ht ht' hK hu hstat N R hℓ (hT _) (hT _)⟩

open Recovery.Letter.Restart.Symmetry (Group3)

theorem measured_rules {N : ℕ → ℕ} (R : ℕ) {β : Group3 →* Equiv.Perm A}
    (e : Experiment.Installed cap y.edit p₀ β M (atTop : Filter ℕ))
    (he : ∀ j i z, e.rules j i z = d₁ (N j) R i z) :
    ∃ T : Reader X₀.F (v₀) r, (∀ X, Reading η o₀ Placement.empty (T X)) ∧
      ∀ j ℓ, ℓ < N j →
        Update g l X₀.h b₀.b (d₀ (N j) R ℓ) (d₀ (N j) R (ℓ+1)) Z pad (e.rules j ℓ)
          K₀' (boxes m (N j) R ℓ) (boxes m (N j) R (ℓ+1))
          (T (boxes m (N j) R ℓ)) (T (boxes m (N j) R (ℓ+1))) (o := o₀) := by
  obtain ⟨T,hT,hstep⟩ := measured Y c I J U W l y p₀ pad cap hd hbudget hZ hs hi hr
    hobs ht ht' hK hu hstat
  refine ⟨T,hT,fun j ℓ hℓ => ?_⟩
  rw [funext (he j ℓ)]
  exact hstep (N j) R ℓ hℓ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Panel
end
