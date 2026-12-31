module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Moments

/-! After the initial single-letter transition, correct the full
private record at each scale. Only the input of a transition is
averaged, so the output still uses the original schedule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage

open Filter Finset MeasureTheory Reference Carrier
open Meet.Reading (Hilbert)
open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open History (Stage Matches predicted)
open Carrier.Contact (Words Follows)
open Carrier.Balance (Book Track NormLE)
open Joining.Projection (Certified Bounds forcing)
open Real (exp)
open scoped Classical Topology

variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m j k M C₀ L₀ k₀ : ℕ} {a : Bounds} {K : Channel (width m) A}
    {hc : Meet.Mixing.Interior K} {r : Tier.Route A (Word A m)}
    {J : Word A m → Law U} {b : U → A} {G : Book (Word A m) U}
    {s : List (Stage (Word A m × U))} {t : Carrier.Balance.Track A r J b G}
    {q : Letters A} {W : Hilbert q} {d D c C K₀ c₀ : ℝ}

open Recovery.Letter.Restart.Symmetry (Group3)
open Carrier.Tier (average Symmetric)

variable {β : Group3 →* Equiv.Perm A}

structure Process (β : Group3 →* Equiv.Perm A) (a : Bounds) (t : Carrier.Balance.Track A r J b G)
    (s : List (Stage (Word A m × U))) where
  law : ℕ → Letters A
  strict : ∀ i, Trace.Strict (law i)
  symmetric : ∀ i, Symmetric β (law i)
  channel : ℕ → Channel (width m) A
  interior : ∀ i, Meet.Mixing.Interior (channel i)
  push : ∀ i, (channel i).push (law i) = law (i+1)
  fit : ∀ i, Certified a (strict i) (strict (i+1)) (rule (interior i) 0)
    (History.retarget t (rule (interior i) 0)) b s

namespace Process

variable (x : Process β a t s)

def input (i : ℕ) : Hilbert (x.law (i+1)) :=
  forcing (x.strict i) (x.strict (i+1)) (History.retarget t (rule (x.interior i) 0)) b s a.j

def step (i : ℕ) := Carrier.advance (x.fit i).fine (x.strict i) (x.push i)

def run (v : Hilbert (x.law 0)) : ∀ i, Hilbert (x.law i) :=
  Nat.rec (motive := fun i => Hilbert (x.law i)) v (fun i V => x.step i (recycle β (x.strict i) V) + x.input i)

theorem run_zero (v : Hilbert (x.law 0)) : x.run v 0 = v := rfl

theorem run_succ (v : Hilbert (x.law 0)) (i : ℕ) :
    x.run v (i+1) = x.step i (recycle β (x.strict i) (x.run v i)) + x.input i := rfl

theorem centered (i : ℕ) :
    (Hilbert.sample (x.law (i+1)) (x.strict (i+1))).law (x.input i) = 0 :=
  ((x.fit i).centered (k := 2) le_rfl).1

theorem input_bound (hk : 2 ≤ k) (i : ℕ) :
    Tier.Slim (x.strict (i+1)) k (a.decay k) (2*a.amount A U m s.length k) (x.input i) :=
  ((x.fit i).centered hk).2.1

theorem links (v : Hilbert (x.law 0)) (hd : 0 < d)
    (hv : ∀ i, Tier.Slim (x.strict i) 2 d D (x.run v i)) (i : ℕ) :
    Trial.Linked (a.settings A U m s.length (half_pos hd) hd (D*exp d*(1-exp (-(d/2)))⁻¹) D)
      m (x.law i) (average β (canon (x.strict i) (x.run v i)))
        (x.law (i+1)) (canon (x.strict (i+1)) (x.run v (i+1))) :=
  (x.fit i).successor (x.push i) (x.run_succ v i) (half_pos hd) hd
    ((hv i).decays (by decide) hd).nonneg
    ((x.symmetric i).average_decays (x.strict i) (by decide) ((hv i).decays (by decide) hd))
    (hv (i+1))

end Process

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
