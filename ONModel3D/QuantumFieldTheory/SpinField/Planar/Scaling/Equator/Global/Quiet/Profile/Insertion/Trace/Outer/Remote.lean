module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Outer.Flux
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Reference.Invariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Reference.Size
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The outer stress is paired with the centered even two-spin
word. Its prediction gains more than one power of the ratio.
One power suffices for the pure dilation considered here. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Real NonGaussian MeasureTheory Stress.Fixed
open Window.Ramp.Budget.Plan.Scale (State)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Rigid.Special.WallFilter (Reading)
open Rigid.Special.Source.Reference (remote_invariant RemoteInvariant threshold minimum
  spread_pos width_bound)
open Rigid.Special.Source.Reference renaming spread → spanBound
open Selection.Observation.Estimate.Discrete (Raw vector)
open Selection.Speed (spacing)

variable {ν : State} {F : Frame} {L B C q s v P H : ℝ} {k N : ℕ} {X : Observable} {z : Site}

theorem outer_ratio (hF : F.ν = ν) (h : RemoteInvariant ν k N q C)
    (hk : 0 < k) (hN : 64 ≤ N) (hq : 1 < q) (hC : 0 < C)
    (ht : threshold N (-B) ≤ F.t) (hs : |s| ≤ B) (hv : |v| ≤ 1)
    (hL : minimum k B ≤ L) (hx : IsScalarProbe X) (hy : Reading F.ν (L/64*exp F.t) X)
    (hz : z ∈ Count.annulus (Count.inner (exp F.t) L)) :
    |F.traceRatio (F.tracePoint s v) (shift z X)| ≤
      (C*(128*spanBound B/L))*prediction X (Count.inner (exp F.t) L) := by
  let w := width (F.t+s-v)
  let r := Count.inner (exp F.t) L
  obtain ⟨hl,hu⟩ := abs_le.mp hs
  have ht' : threshold N s ≤ F.t :=
    (max_le_max le_rfl (sub_le_sub_left hl _)).trans ht
  obtain ⟨hw,hw'⟩ := width_bound hN ht' hv
  have hb : spanBound s ≤ spanBound B :=
    add_le_add (exp_le_exp.mpr (by linarith only [hu] : s+1 ≤ B+1)) le_rfl
  have hw₁ : (w:ℝ) ≤ spanBound B*exp F.t :=
    hw'.trans (mul_le_mul_of_nonneg_right hb (exp_pos _).le)
  have hl₁ : 128 ≤ L := (le_max_left ..).trans hL
  have hl₂ : 128 * (k:ℝ) * spanBound B ≤ L := (le_max_right ..).trans hL
  have h₀ : 0 ≤ F.t := (le_max_left ..).trans ht
  have hR : 128 ≤ L*exp F.t := hl₁.trans
    (le_mul_of_one_le_right (by linarith only [hl₁]) (one_le_exp h₀))
  have hr := Count.inner_bounds hR
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr.1
  have hw₂ : k*w ≤ r := by
    have he : ((k*w:ℕ):ℝ) ≤ r := by
      rw [Nat.cast_mul]
      linarith only [mul_le_mul_of_nonneg_right hl₂ (exp_pos F.t).le,
        mul_le_mul_of_nonneg_left hw₁ (Nat.cast_nonneg k),hr.2.2]
    exact_mod_cast he
  have hw₃ : (w:ℝ) / r ≤ 1 := (div_le_one hr').mpr
    (Nat.cast_le.mpr ((Nat.le_mul_of_pos_left _ hk).trans hw₂))
  have hw₄ : ((w:ℝ)/r)^q ≤ 128 * spanBound B/L := by
    refine (rpow_le_rpow_of_exponent_ge
      (div_pos (Nat.cast_pos.mpr (width_pos _)) hr') hw₃ hq.le).trans ?_
    rw [rpow_one,div_le_div_iff₀ hr' (by linarith only [hl₁] : 0 < L)]
    exact le_of_mul_le_mul_right (by
      linarith only [mul_le_mul_of_nonneg_right hw₁ (show 0 ≤ L*exp F.t from by linarith only [hR]),
        mul_le_mul_of_nonneg_left hr.2.2 (mul_nonneg (spread_pos B).le (exp_pos F.t).le)]) (exp_pos F.t)
  have hz' : 10*((r:ℝ)+r) < ‖z‖ := by
    change 10*((Count.inner (exp F.t) L:ℝ)+Count.inner (exp F.t) L) < _
    linarith only [(Count.mem_annulus.mp hz).2]
  exact (h (F := { F with A := X }) hF hw hw₂ (b := L/64*exp F.t) le_rfl
    hx.orthogonal hy z hz').trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hw₄ hC.le) (prediction_nonneg ..))

theorem outer_flux (hν : IsFreeBoundaryState betaChi ν) (B : ℝ) :
    ∃ b t D : ℝ, 128 ≤ b ∧ 0 ≤ t ∧ 0 < D ∧ ∀ {F : Frame} {U : Raw} {s v L P : ℝ},
      F.ν = ν → t ≤ F.t → |s| ≤ B → |v| ≤ 1 → b ≤ L →
      (∀ σ, (U σ).trace = 0) → F.V = vector (spacing F.t) U →
      let T := Count.corrected (spacing F.t) U F.A
      Entries (exp F.t) L P T → (∀ i j, Reading F.ν (L/64*exp F.t) (T i j)) →
      |F.traceRatio (F.tracePoint s v) (F.flux L)| ≤ D*P/L := by
  obtain ⟨k,N,q,C,hk,hN,hq,hC,h⟩ := remote_invariant hν
  obtain ⟨H,hH,he⟩ := edge
  have hb := spread_pos B
  have hp := Count.volumeCost_pos
  refine ⟨minimum k B,threshold N (-B),9*(C*(128*spanBound B)*(Count.volumeCost*(H*33))),
    le_max_left ..,le_max_left ..,by positivity,?_⟩
  intro F U s v L P hF ht hs hv hL hu hV T ht' hm
  have hl : 128 ≤ L := (le_max_left ..).trans hL
  have hl' : 0 < L := by linarith only [hl]
  have h₀ : 0 ≤ F.t := (le_max_left ..).trans ht
  have hr := hl.trans (le_mul_of_one_le_right hl'.le (one_le_exp h₀))
  refine (flux_ratio hl' hr hu hV ht' hH he
    (show 0 ≤ C*(128*spanBound B/L) by positivity) ?_).trans_eq (by ring)
  exact fun i j _ hz => outer_ratio hF h hk hN hq hC ht hs hv hL (ht'.scalar i j) (hm i j) hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
