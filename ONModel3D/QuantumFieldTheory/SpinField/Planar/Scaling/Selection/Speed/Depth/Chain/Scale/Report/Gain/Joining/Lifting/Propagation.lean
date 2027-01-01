module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spectrum.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Column
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal.Box

/-! To estimate a fixed number of stationary steps let the initial
level of a moving experiment tend to infinity. Use the same terminal
screen on the whole interval before taking the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting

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



open Tier (Slim lo)
open Carrier.Balance (FixedOn slim_lower)
open Joining.Projection (endRate endCost endRate_pos)
open Passage (Process Approaches Tests)
open Spectrum (Base)
open Growth (Shielded forward forward_slim)
open Meet.Taylor (table)
open Real (log)

variable {x : Process β a t s} {y : Base β K q} {i n N : ℕ} {B : ℝ}

set_option maxHeartbeats 1000000 in
omit [Nonempty A] in
theorem slim_limit {ι : Type} {l : Filter ι} [l.NeBot] {p : ι → Letters A}
    (h₀ : ∀ i, Trace.Strict (p i)) (h₁ : Trace.Strict q)
    (hp : Words l p q) (hk : 1 ≤ k) {V : ∀ i, Hilbert (p i)}
    (h : Follows l p q V W) (hv : ∀ i, Slim (h₀ i) k d D (V i)) :
    Slim h₁ k d D W := by
  refine ⟨(Passage.tests hp h).moment hp h₀ h₁ hk (.of_forall fun i => (hv i).whole),fun r => ?_⟩
  have hf := (h.localize hp h₀ h₁ (box (r+1))).sub (h.localize hp h₀ h₁ (box r))
  refine ((Passage.tests hp hf).moment hp h₀ h₁ hk (.of_forall fun i => ?_)).2
  exact ⟨(Tier.step_lp (hp := h₀ i) hk (hv i).whole r (r+1)).1,(hv i).step r⟩

set_option maxHeartbeats 1000000 in
theorem propagated (hw : Words atTop x.law q) (ha : Approaches atTop x.interior y.interior)
    (hs : Shielded x c C) (hc : 0 < c) (hC : 0 ≤ C) (hk : 2 ≤ k) (hd : 0 < d)
    {V : ∀ i, Hilbert (x.law i)} (hf : Follows atTop x.law q V W)
    (hv : ∀ i, Slim (x.strict i) (2*k) d D (V i)) (n : ℕ) :
    Slim y.strict k (min d (endRate k c d))
      (max D (endCost k c C d D)*(width m:ℝ)^(3*n)) ((y.step^n) W) := by
  have ht (j i : ℕ) :
      Slim (x.strict (i+j)) k (min d (endRate k c d))
        (max D (endCost k c C d D)*(width m:ℝ)^(3*j)) (forward x i (i+j) (V i)) := by
    simpa only [Nat.add_sub_cancel_left] using forward_slim hs hc hC hk hd (hv i) (Nat.le_add_right i j)
  have hw' (j : ℕ) : Words atTop (fun i => x.law (i+j)) q :=
    fun S z => (hw S z).comp (tendsto_add_atTop_nat j)
  have hα := lt_min hd (endRate_pos k hc hd hk)
  have hp (j : ℕ) : Follows atTop (fun i => x.law (i+j)) q
      (fun i => forward x i (i+j) (V i)) ((y.step^j) W) := by
    induction j with
    | zero =>
      simp only [Nat.add_zero,Growth.forward_self,pow_zero,one_apply_eq_self]
      exact hf
    | succ j ih =>
      have hm : Approaches atTop (fun i => x.interior (i+j)) y.interior :=
        fun w u => (ha w u).comp (tendsto_add_atTop_nat j)
      have he := Passage.transfer_step hm (hw' j) ih (fun i => (x.fit (i+j)).fine)
        y.homogeneous (fun i => x.strict (i+j)) y.strict (fun i => x.push (i+j)) y.fixed
      refine Carrier.Spin.Signal.follows_of_box (hw' (j+1)) (fun i => x.strict (i+(j+1)))
        y.strict (k := 1) le_rfl (half_pos hα)
        (.of_forall fun i => (slim_lower (ht (j+1) i) (by omega) hk).decays (by decide) hα) ?_
      intro r u
      rw [pow_succ',mul_apply_eq_comp]
      refine (he r u).congr fun i => ?_
      rw [← Nat.add_assoc i j 1,Growth.forward_succ x (Nat.le_add_right i j)]
      rfl
  exact slim_limit (fun i => x.strict (i+n)) y.strict (hw' n) (by omega) (hp n) (ht n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting
end
