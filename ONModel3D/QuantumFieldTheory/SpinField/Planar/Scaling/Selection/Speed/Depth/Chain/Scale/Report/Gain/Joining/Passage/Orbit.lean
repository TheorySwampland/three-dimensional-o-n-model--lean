module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Process
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Constant

/-! The sequence used for the moment estimates has an ordinary linear
recursion. The only averaging required after initialization is on the
new source. No group symmetry is needed at an intermediate grade. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage

section

open Reference Carrier
open Meet.Reading (Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open Carrier.Tier (Symmetric Respects)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m : ℕ} {β : Group3 →* Equiv.Perm A} {K : Channel (width m) A}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem project_between {r : ℕ} {p q : Letters A} {L : Channel (width r) A}
    (hp : Symmetric β p) (hq : Symmetric β q)
    (h₀ : Respects β K) (h₁ : Respects β L)
    (hh : Homogeneous p) (hs : ∀ E x, 0 < entries p E x) (hl : L.push p = q)
    (T : Hilbert p →L[ℝ] Hilbert q) (he : T = Carrier.advance hh hs hl) (Y : Hilbert p) :
    hq.projection h₀ (T Y) = T (hp.projection h₀ Y) := by
  rw [he,project_same hq h₀ h₁,project_same hp h₀ h₁]
  exact hp.project_advance h₁ hq hh hs hl Y

end

section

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

open Carrier.Tier (Respects Slim)

namespace Process

set_option maxRecDepth 4096

variable (x : Process β a t s) (hK : Respects β K) {v : Hilbert (x.law 0)}
local notation "E₀" => 2*a.amount A U m s.length k

def addition (i : ℕ) := (x.symmetric (i+1)).projection hK (x.input i)

def orbit (v : Hilbert (x.law 0)) : ∀ i, Hilbert (x.law i) :=
  Nat.rec (motive := fun i => Hilbert (x.law i)) ((x.symmetric 0).projection hK v)
    (fun i Y => x.step i Y + x.addition hK i)

theorem orbit_zero (v : Hilbert (x.law 0)) :
    x.orbit hK v 0 = (x.symmetric 0).projection hK v := rfl

theorem orbit_succ (v : Hilbert (x.law 0)) (i : ℕ) :
    x.orbit hK v (i+1) = x.step i (x.orbit hK v i) + x.addition hK i := rfl

theorem addition_eq (i : ℕ) :
    x.addition hK i = recycle β (x.strict (i+1)) (x.input i) := by
  unfold addition
  exact (recycle_eq (x.symmetric (i+1)) hK (k := 2) le_rfl (a.decay_pos (by decide))
    (x.input_bound le_rfl i)).symm

theorem addition_slim (hk : 2 ≤ k) (i : ℕ) :
    Slim (x.strict (i+1)) k (a.decay k/2) (projectedCost (a.decay k) E₀) (x.addition hK i) := by
  unfold addition
  exact project_slim (x.symmetric _) hK hk (a.decay_pos (by omega)) (x.input_bound hk i)

set_option maxHeartbeats 1600000 in
theorem project_step (hi : ∀ i, Respects β (x.channel i)) (i : ℕ) (Y : Hilbert (x.law i)) :
    (x.symmetric (i+1)).projection hK (x.step i Y) = x.step i ((x.symmetric i).projection hK Y) := by
  exact project_between (A := A) (K := K) (β := β) (r := m) (p := x.law i)
    (q := x.law (i+1)) (L := x.channel i) (x.symmetric i) (x.symmetric (i+1)) hK (hi i)
    (x.fit i).fine (x.strict i) (x.push i) (x.step i) rfl Y

theorem orbit_invariant (hi : ∀ i, Respects β (x.channel i)) (v : Hilbert (x.law 0)) (i : ℕ) :
    (x.symmetric i).projection hK (x.orbit hK v i) = x.orbit hK v i := by
  induction i with
  | zero => rw [x.orbit_zero,project_twice]
  | succ i ih =>
    rw [x.orbit_succ,map_add,x.project_step hK hi,ih,addition,project_twice]

end Process

end

/-! The mean of each updated vector vanishes on its own law.
Averaging over letters and lattice symmetries preserves that identity. -/

section

open Filter Finset MeasureTheory Reference Carrier
open Meet.Reading (Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open Carrier.Tier (average Symmetric Respects Slim)
open Carrier.Feedback (summed)
open Real (exp)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {m k : ℕ}
    {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A} {p : Letters A}
    {hp : Trace.Strict p} {V X W Z : Hilbert p} {d D e E : ℝ}

open Recovery.Letter (Word)
open scoped RealInnerProductSpace

theorem projected_zero (hs : Symmetric β p) (hK : Respects β K)
    (hp : Trace.Strict p) (h : (Hilbert.sample p hp).law V = 0) :
    (Hilbert.sample p hp).law (hs.projection hK V) = 0 := by
  rw [hs.project,map_smul,map_sum]
  suffices ∑ g : Group3, (Hilbert.sample p hp).law ((hs.action hK).operator g⁻¹ V) = 0 by
    rw [this,smul_zero]
  refine sum_eq_zero fun g _ => ?_
  change ⟪(Hilbert.tests p).one,(hs.action hK).operator g⁻¹ V⟫ = 0
  rw [← (hs.action hK).operator_unit g⁻¹,Tier.operator_inner]
  exact h

variable [Nonempty A] {U : Type} [Fintype U] [Nonempty U] [MeasurableSpace U]
    [MeasurableSingletonClass U] {r : Tier.Route A (Word A m)}
    {J : Word A m → UniqueCFT.Report.Law U} {b : U → A}
    {G : Balance.Book (Word A m) U} {t : Carrier.Balance.Track A r J b G}
    {a : Joining.Projection.Bounds} {s : List (History.Stage (Word A m × U))}

theorem Process.orbit_center (x : Process β a t s) (hK : Respects β K)
    {v : Hilbert (x.law 0)} (hv : (Hilbert.sample (x.law 0) (x.strict 0)).law v = 0) (i : ℕ) :
    (Hilbert.sample (x.law i) (x.strict i)).law (x.orbit hK v i) = 0 := by
  induction i with
  | zero =>
    rw [x.orbit_zero]
    exact projected_zero (x.symmetric 0) hK _ hv
  | succ i ih =>
    have he := (Joining.Projection.adjoint_advance (x.fit i).fine (x.strict i)
      (x.interior i) (x.push i) (x.orbit hK v i)).mean (x.strict i) (x.strict (i+1))
    rw [x.orbit_succ,map_add,addition,projected_zero _ _ _ (x.centered i),add_zero,step,he]
    exact Joining.Projection.block_zero _ _ ih _

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
