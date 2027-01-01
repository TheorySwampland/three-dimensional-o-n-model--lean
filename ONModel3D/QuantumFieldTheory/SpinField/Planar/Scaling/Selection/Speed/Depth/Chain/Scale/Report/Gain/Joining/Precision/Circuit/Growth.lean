module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Admissible
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.PlaneLimit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exhaust

/-! Recover the true full-plane evolution from the clipped finite trial at each fixed layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit

open Finset Network Network.Flow Acceleration Calibration
open Slot (Mass Room)
open Letter.Period.Magnetic.Report (zone)
open Cluster (Scheme)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Gap.Broad (Buffer Solution)
open Meet.Terminal (rule)
open Recovery.Letter (Word)
open Parent (Entries Length)
open Turn
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Frame κ} {u r H δ γ t C J q R Z K₁ T : ℝ}
    {η : Wide} {m a : ℕ} (g : Scheme F u r H δ m a) (l : Length F u r δ)
    {h : Room F u η γ} {o : F.Tables} {U : A → Mass F u}
    {K : Reference.Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {b : Buffer F m u (Length.width F δ) t} (y : Solution b h o U hc J C)
    (p : Law A) (d : Entries A F (r*(1/2+δ)) r) (pad : A) (x : Bundle.Pair F u r)
    (M : Finset Site) (P : Site → Word A m → Law A) {S S' : Finset (Finset Site)}

open Precision.Count (Connected)
open Acceleration.Support (Space)
open Filter
open scoped Topology

variable {ι : Type} {f : Filter ι} {G ε : ℝ} (cap : Experiment.Capacity hc J ε G)
    {N : ℕ} {Y : Finset Site} {M₀ : ℕ → Finset Site} {E : ℕ → Finset (Finset Site)}

variable (q : ℝ) (base : Source A F (r*(1/2+δ)) r H)
    (xs : ℕ → Bundle.Pair F u r)
    (v : ℕ → Entries A F (r*(1/2+δ)) r)

variable {base' : ι → Source A F (r*(1/2+δ)) r H}
    {xs' : ι → ℕ → Bundle.Pair F u r} {n : ι → ℕ} {R₀ : ι → ℕ → Finset Site}

local notation "E₀" => (fun j i => Finset.filter (Connected H) (Finset.powerset (R₀ j i)))
local notation "M₁" => (fun j i => R₀ j (i+1))
local notation "d₁" => (fun j => stage g l y p pad cap q (base' j) (xs' j) (E₀ j) (M₁ j) (n j))
local notation "v₁" => field g l y p pad cap q base xs

set_option maxHeartbeats 800000 in
theorem stage_limit [f.NeBot]
    (hn : Tendsto n f atTop) (hr : ∀ i, Tendsto (fun j => R₀ j i) f atTop)
    (he : Continuous y.output)
    (hb : ∀ X hx, Tendsto (fun j => base' j X hx) f (𝓝 (base X hx)))
    (hx : ∀ i, Coordinates q f (fun j => xs' j i) (xs i))
    (hs : ∀ j i, Safe l h m ε (d₁ j i)) (i : ℕ) :
    Tendsto (fun j => d₁ j i) f (𝓝 (v₁ i)) := by
  induction i with
  | zero =>
    rw [field]
    refine tendsto_pi_nhds.mpr fun Y => ?_
    by_cases hy : Connected H Y
    · rw [seed_entry base hy]
      refine (hb Y hy).congr' ?_
      filter_upwards [labels_eventually (hr 0) hy] with j hj
      rw [stage_zero,trim_at hj,seed_entry _ hy]
    rw [seed,dite_eq_right hy]
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun j => ?_)
    exact (stage_off g l y p pad cap q (base' j) (xs' j)
      (E := E₀ j) (M₀ := M₁ j) (N := n j) (Y := Y) 0 (fun h => hy (mem_filter.mp h).2)).symm
  | succ i ih =>
    have hk : Safe l h m ε (v₁ i) :=
      safe_limit l _ ih (Eventually.of_forall fun j => hs j i)
    have hp := rules_limit l y p (v₁ i) (corrected l y p (v₁ i) cap) ih
      (P' := fun j => corrected l y p (d₁ j i) cap)
      (hr (i+1)) (Eventually.of_forall fun j =>
        guard_controlled l y p _ (M₁ j i) cap (hs j i)) (guard_mass l y p _ cap hk)
    have ht := plane_limit g l y p _ pad _ _ ih (hx i) he hp
    rw [field]
    refine tendsto_pi_nhds.mpr fun Y => ?_
    by_cases hy : Connected H Y
    · refine (tendsto_pi_nhds.mp ht Y).congr' ?_
      filter_upwards [hn.eventually (eventually_gt_atTop i),
        labels_eventually (hr (i+1)) hy,labels_cover m g.nonneg (hr i) Y]
        with j hj hyj hcj
      rw [stage_succ g l y p pad cap q (base' j) (xs' j) hj,trim_at hyj]
      exact (step_local g l y p _ pad _ _ _ (mem_powerset.mp (mem_filter.mp hyj).1)
        hcj q).symm
    rw [plane_disconnected g l y p _ pad _ _ q hy]
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun j => ?_)
    exact (stage_off g l y p pad cap q (base' j) (xs' j)
      (E := E₀ j) (M₀ := M₁ j) (N := n j) (Y := Y) (i+1)
      (fun h => hy (mem_filter.mp h).2)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
