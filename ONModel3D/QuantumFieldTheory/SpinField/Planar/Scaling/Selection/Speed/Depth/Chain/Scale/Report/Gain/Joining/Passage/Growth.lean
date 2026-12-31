module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Admissible

/-! Recover the original, nonaveraged outputs by a single correction
at the current layer. Earlier corrections have already been averaged. -/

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

open Carrier.Tier (Respects Slim)

section

namespace Process

variable (x : Process β a t s) (hK : Respects β K) {v : Hilbert (x.law 0)}
local notation "E₀" => 2*a.amount A U m s.length k

def original (v : Hilbert (x.law 0)) (i : ℕ) :=
  restore (x.symmetric (i+1)) hK (x.orbit hK v (i+1)) (x.input i)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem original_eq (v : Hilbert (x.law 0)) (i : ℕ) :
    x.original hK v i = x.step i (x.orbit hK v i) + x.input i := by
  unfold original
  exact restore_update (x.symmetric (i+1)) hK (V := x.orbit hK v (i+1))
    (X := x.step i (x.orbit hK v i)) (Z := x.input i) (x.orbit_succ hK v i)

theorem original_slim (hk : 2 ≤ k) (i : ℕ)
    (hy : Slim (x.strict (i+1)) k d D (x.orbit hK v (i+1))) :
    Slim (x.strict (i+1)) k (restoreRate d (a.decay k))
      (restoreCost D (a.decay k) E₀) (x.original hK v i) :=
  restore_slim (x.symmetric _) hK hk (a.decay_pos (by omega)) hy (x.input_bound hk i)

variable {x hK}

set_option maxRecDepth 4096 in
theorem orbit_eq (hi : ∀ i, Respects β (x.channel i)) (hk : 2 ≤ k)
    (hc : 0 < c) (hd : 0 < d) (hv : Slim (x.strict 0) k c C v)
    {B : ℕ → ℝ} (hy : ∀ i, Slim (x.strict i) k d (B i) (x.orbit hK v i)) (i : ℕ) :
    recycle β (x.strict i) (x.run v i) = x.orbit hK v i := by
  induction i with
  | zero =>
    rw [x.run_zero,x.orbit_zero]
    exact recycle_eq (x.symmetric 0) hK hk hc hv
  | succ i ih =>
    rw [x.run_succ,ih,← x.original_eq hK v]
    rw [recycle_eq (x.symmetric _) hK hk
      (restoreRate_pos hd (a.decay_pos (by omega))) (x.original_slim hK hk i (hy (i+1)))]
    rw [original,restore_project _ _ (x.orbit_invariant hK hi v _) _]

theorem run_original (hi : ∀ i, Respects β (x.channel i)) (hk : 2 ≤ k)
    (hc : 0 < c) (hd : 0 < d) (hv : Slim (x.strict 0) k c C v)
    {B : ℕ → ℝ} (hy : ∀ i, Slim (x.strict i) k d (B i) (x.orbit hK v i)) (i : ℕ) :
    x.run v (i+1) = x.original hK v i := by
  rw [x.run_succ,orbit_eq hi hk hc hd hv hy,x.original_eq]

end Process

end

/-! A single common tail bound on the averaged orbit suffices to
test every original transition, including the first one. -/

section

namespace Process

variable (x : Process β a t s) (hK : Respects β K) {v : Hilbert (x.law 0)}
local notation "E₀" => 2*a.amount A U m s.length k

variable {x hK}

theorem run_uniform (hi : ∀ i, Respects β (x.channel i)) (hk : 2 ≤ k)
    (hc : 0 < c) (hd : 0 < d) (hv : Slim (x.strict 0) k c C v)
    (hy : ∀ i, Slim (x.strict i) k d D (x.orbit hK v i)) (i : ℕ) :
    Slim (x.strict i) k (min c (restoreRate d (a.decay k)))
      (max C (restoreCost D (a.decay k) E₀)) (x.run v i) := by
  cases i with
  | zero => exact hv.mono (min_le_left _ _) (le_max_left _ _)
  | succ i =>
    rw [run_original (B := fun _ => D) hi hk hc hd hv hy]
    exact (x.original_slim hK hk i (hy _)).mono (min_le_right _ _) (le_max_right _ _)

theorem uniform_output (hi : ∀ i, Respects β (x.channel i)) (hk : 2 ≤ k)
    (hc : 0 < c) (hd : 0 < d) (hv : Slim (x.strict 0) k c C v)
    (hy : ∀ i, Slim (x.strict i) k d D (x.orbit hK v i)) :
    ∀ i, Slim (x.strict i) 2 (min c (restoreRate d (a.decay k)))
      (max C (restoreCost D (a.decay k) E₀)) (x.run v i) :=
  fun i => Balance.slim_lower (run_uniform hi hk hc hd hv hy i) (by omega) hk

end Process

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
