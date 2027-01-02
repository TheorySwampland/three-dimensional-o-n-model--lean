module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Cross.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.CellTime
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Direction.Adjacent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Horizon.Neighbor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine.Reference
import Mathlib.Tactic.Linarith

/-! Use the native block equation and the adjacent chart at one common cutoff. The second time is exactly the successor of the first, also for the moving cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Cross

open Critical Filter Finset Reference PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (positive)
open Meet.Resolvent (Sequence)
open Actual Potential
open Actual.Ancestor
open Actual.Ancestor.Insert (pair before after)
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Selection.Letter.Packet.Field (Model)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Recovery.Letter (Word)
open Real (exp)
open scoped Classical Topology

variable {A X I : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [Fintype I] [FiniteDimensional ℝ X] {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g l : Filter ℕ} {w J : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Word A m)} {f : ℕ → Update.Layers A}
    {S : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {p : Potential.Profile v g w Z D hκ r f S χ} {B : OrthonormalBasis I ℝ X}
    (d : Directions p B)
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Test.Dual A))}
    {U : ℤ → Reference.Expansion ℕ A X} {s j n k t : ℕ} {x y : X}

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

local notation "H" => measured_rows (Jet.row p.R p.F)
local notation "Q₀" => fun t => Test.sample (Z t) (positive (p.hz t) hκ)
local notation "U₀" => fun t => Panel.localWords (Meet.Reading.Sample.law ((Q₀) t)) (H t)
local notation "θ" => fun (s j : ℕ) => Actual.Window.direction R (fun _ => -(j:ℤ)) s
local notation "t₀" => fun (s j : ℕ) => move (-(j:ℤ)) s

open Meet (window)
open Actual.Ancestor.Coordinate.Center (Native)
open Actual.Ancestor.Shift.Scale (radius)

def leading (t : ℕ) {j n : ℕ} (hn : combine n m ≤ S t) (hu : j^2 ≤ n)
    (a : Reverse.Test A n) (i : I) (x : X) :=
  before hκ p.lower v.interior p.F (d.columnAt (B i)) t x (p.R t) hn hu a

def following (t : ℕ) {j n : ℕ} (hn : n ≤ S t) (hu : j^2 ≤ n)
    (a : Reverse.Test A n) (i : I) (x : X) :=
  pair (Advance.panel_read hκ p.lower p.F t x (p.R t) hn) a
    (Posterior.crop hu (Cell.value hκ p.lower (d.columnAt (B i)) t x (p.R t) (j^2)))

def Updated (k j t : ℕ) (e : ℝ) (n : ℕ) : Prop :=
  ∃ hn : combine n m ≤ S t, ∃ hn' : n ≤ S (t+1),
    ∀ (hu : j^2 ≤ n) (hv : (j-1)^2 ≤ n) (a : Reverse.Test A n), (∀ z, |a z| ≤ 1) →
      ∀ i : I, ∀ x, ‖x‖ ≤ 1 →
        testNorm k 1 (leading d t hn hu a i x -
          pull B.toBasis ((H t).forward (D.pull v.K)) (following d (t+1) hn' hv a)
            x (B i)) ≤ e

variable {u : ℕ → ℕ}

theorem update (hp : p.Certified)
    (hnative : ∀ n, Native g hκ p.lower (fun s => p.R s+1) p.Y p.F n)
    (hw : Horizon.Wide g l w J (cellScale u) p.R S)
    (k b P : ℕ) :
    ∀ᶠ s in l, (t₀) s (u s-1) = (t₀) s (u s)+1 ∧
      ∀ n ≤ ⌈exp ((b:ℝ)*u s)⌉₊,
        Updated d k (u s) ((t₀) s (u s)) (2 * cellScale u s ^ P) n := by
  let i : Meet.Trajectory.Position l (cellScale u) :=
    ⟨fun s => -(u s:ℤ),2,by norm_num,by
      filter_upwards [hw.active.large] with s hs
      simp only [Int.natAbs_neg,Int.natAbs_natCast,cell_log] at *
      linarith⟩
  obtain ⟨ht,hr⟩ := cell_position hw
  have h₁ := d.step hnative ht hw.active hr k (2*b) P
  have h₂ := d.adjacent hp hnative ht (hw.next_position i) hw.active hr (hw.next_time i) k (2*b) P
  filter_upwards [h₁,h₂,hw.moving_next i,(cell_top hw).eventually_ge_atTop 4]
    with s hs ht' he hj
  constructor
  · have h : -((u s-1:ℕ):ℤ) = -(u s:ℤ)+1 := by omega
    change move (-((u s-1:ℕ):ℤ)) s = _
    rw [h]
    exact he
  intro n hn
  have hdim : (4:ℝ) ≤ u s := by exact_mod_cast hj
  have hn₀ : n ≤ radius (cellScale u) (2*b) s := by
    refine hn.trans (Nat.ceil_mono (Real.exp_le_exp.mpr ?_))
    rw [cell_log,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_left hdim (Nat.cast_nonneg (α := ℝ) b),
      Nat.cast_nonneg (α := ℝ) b]
  obtain ⟨hd,hf⟩ := hs n hn₀
  obtain ⟨_,hd',ha⟩ := ht' n hn₀
  have hs' : window (cellScale u) s ^ 2 ≤ (((u s-1)^2:ℕ):ℝ) := by
    rw [cell_log,Nat.cast_pow,Nat.cast_sub (by omega : 1 ≤ u s),Nat.cast_one]
  have hl := hs'.trans (Nat.cast_le.mpr (Nat.pow_le_pow_left (Nat.sub_le (u s) 1) 2))
  refine ⟨hd,hd',fun hu hv a hA b x hx => ?_⟩
  have hb := (B.orthonormal.norm_eq_one b).le
  rw [two_mul]
  exact (WordJet.Refine.triangle _ _ _ _).trans (add_le_add
    (hf hu hv hl hs' x hx (B b) hb a hA) (ha hv hv hs' hs' x hx (B b) hb a hA))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Cross
end
