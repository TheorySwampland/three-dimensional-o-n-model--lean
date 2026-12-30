module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Stage.Definition

/-! Clump alarms on the full letter field and on the paired table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Stage

open MeasureTheory Reference Carrier Readout
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Carrier.Spin (carryWord)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open Real (sqrt)
open scoped Classical

local notation "moveBox" => StatisticalMechanics.move

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {β : Group3 →* Equiv.Perm A} {x y : Layer A} {v : Parameters}
    {K M m r t R : ℕ} {θ ζ U : ℝ} {X Y : Level K}
    {j : Fin (K^2+1)} {e : Bool × Bool} {z : Site}

variable (F : Frame v β x m r R θ)

def Frame.test (X : Level K) (j : Fin (K^2+1)) (e : Bool × Bool) : (Site → A) → ℝ :=
  Readout.signal x.p x.q F.T θ (sqrt v.d) (4*v.d^X.exponent) X.bands j e

def Frame.event (X : Level K) (z : Site) (j : Fin (K^2+1)) (e : Bool × Bool) : Set (Word A R) :=
  occurs x.p x.q F.T θ (sqrt v.d) (4*v.d^X.exponent) X.bands z j e

def Frame.pair (X : Level K) (l : ℕ) (j : Fin (K^2+1)) (e : Bool × Bool) : Set (Word A R) :=
  twin x.p x.q F.T θ (sqrt v.d) (4*v.d^X.exponent) X.bands 0 (pole l) j e

def Frame.outer (w : Site → A) := flag F.O ((box R).restrict w)

/-- One upper bound valid for all tests of this layer and stage. -/
def Frame.Priced (X : Level K) (U : ℝ) : Prop :=
  ∀ j e, x.first (X.wall j) (F.test X j e) ≤ U ∧ x.second (X.wall j) (F.test X j e) ≤ U

theorem Frame.read (X : Level K) (j : Fin (K^2+1)) (e : Bool × Bool) :
    Reads (box (X.bands.edge j + m)) (F.test X j e) := signal_reads

theorem Frame.test_carry (X : Level K) (j : Fin (K^2+1)) (e : Bool × Bool)
    (a : Group3) (w : Site → A) :
    F.test X j e (Spin.carry β a w) = F.test X j e w :=
  signal_carry F.base.sym F.base.sym' F.fixed a w

theorem Frame.read_outer : Reads (box R \ box r) F.outer :=
  Readout.ring F.O F.main.ring

theorem Frame.outer_small :
    expect x.p F.outer ≤ v.d^(1/5:ℝ) ∧ expect x.q F.outer ≤ v.d^(1/5:ℝ) := by
  have he : Represents (flag F.O) F.outer := fun _ => rfl
  have h := F.ring
  rw [he.both_eq] at h
  exact ⟨(le_add_of_nonneg_right (F.read_outer.expect_nonneg x.q)).trans h,
    (le_add_of_nonneg_left (F.read_outer.expect_nonneg x.p)).trans h⟩

theorem Frame.represents (h : Fits v m r R t X) (hz : z ∈ box v.n)
    (j : Fin (K^2+1)) (e : Bool × Bool) :
    Represents (flag (F.event X z j e)) (F.test X j e ∘ Reference.shift z) := by
  refine signal_represents fun _ hx =>
    Critical.Cut.box_subset ?_ (Carrier.translated_box_mem hz hx)
  exact (Nat.add_le_add_left (Nat.add_le_add_right (X.bands.bound j) _) _).trans h.outer

theorem Frame.pair_represents {l : ℕ} (h : Fits v m r R t X) (hz : pole l ∈ box v.n)
    (j : Fin (K^2+1)) (e : Bool × Bool) :
    Represents (flag (F.pair X l j e)) (paired l (F.test X j e)) := by
  have h₀ := F.represents h (Stress.Fixed.Construction.WallGate.origin_mem _) j e
  have he : F.test X j e ∘ Reference.shift 0 = F.test X j e := by
    funext w
    exact congrArg (F.test X j e) (funext fun i => congrArg w (zero_add i))
  rw [he] at h₀
  exact h₀.inter (F.represents h hz j e)

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
