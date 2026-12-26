module

public import ONModel3D.StatisticalMechanics.Cylinder.Band.Monotone
public import ONModel3D.StatisticalMechanics.Cylinder.Band.Binomial
public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Path
import Mathlib.Tactic

/-! Time-period limits for the two-point moment and the replicated run. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band

open MeasureTheory Filter
open Periodic (T law)
open scoped Topology

variable {N L : ℕ+} {β : ℝ} {n k d a : ℕ}

def profile (i : Fin N) (k : ℕ) (s : Row N L n) : ℝ :=
  ∑ j : Fin (k+1), Cyclic.coeff k j * (s ((↑(2*j.val) : ZMod n),0)).val i

theorem continuous_profile (L : ℕ+) (n : ℕ) (i : Fin N) (k : ℕ) :
    Continuous (profile (L := L) (n := n) i k) := by
  unfold profile
  fun_prop

def finiteMoment (L : ℕ+) (β : ℝ) (i : Fin N) (k d n : ℕ) [NeZero n] :=
  cross β (profile (L := L) (n := n) i k) (profile i k) d

def finiteRun (L : ℕ+) (β : ℝ) (i : Fin N) (k d a n : ℕ) [NeZero n] :=
  run β (profile (L := L) (n := n) i k) d (2*a)

theorem moment_limit (hβ : 0 ≤ β) (hk : 0 < k) (L : ℕ+) (i : Fin N) (d : ℕ) :
    Tendsto (fun n : ℕ+ => finiteMoment L β i k d n.val) atTop (𝓝 (moment L β i k d)) := by
  have hc : Continuous (fun s => W i k 0 s * W i k (spot L d) s) :=
    (continuous_W i k _).mul (continuous_W i k _)
  refine (Increment.path_limit L hβ (show 0 < 2*k by omega) hc).congr fun n => ?_
  simp [finiteMoment,cross,W,profile,Periodic.slice,row,spot,Cyclic.coeff]

theorem high_limit (hβ : 0 ≤ β) (hk : 0 < k) (L : ℕ+) (i : Fin N) (d a : ℕ) :
    Tendsto (fun n : ℕ+ => finiteRun L β i k d a n.val) atTop (𝓝 (high L β i k d a)) := by
  refine (Increment.path_limit L hβ (show 0 < 2*k by omega) (continuous_batch L i k d a)).congr
    fun n => ?_
  simp [finiteRun,run,batch,W,profile,Periodic.slice,row,spot,Cyclic.coeff]

theorem moment_nonneg (hβ : 0 ≤ β) (hL : Even L.val) (hk : 0 < k) (i : Fin N)
    (hd : d ≤ L.val) : 0 ≤ moment L β i k d :=
  ge_of_tendsto (moment_limit hβ hk L i d) <| Eventually.of_forall fun n =>
    cross_nonneg hβ hL (continuous_profile L n.val i k) hd

theorem moment_power (hβ : 0 ≤ β) (hL : Even L.val) (hk : 0 < k) (i : Fin N)
    (ha : 2*a*d ≤ L.val) : moment L β i k d ^ a ≤ high L β i k d a :=
  le_of_tendsto_of_tendsto' ((moment_limit hβ hk L i d).pow a) (high_limit hβ hk L i d a)
    (fun n => replicate hβ hL (continuous_profile L n.val i k) ha)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band
end
