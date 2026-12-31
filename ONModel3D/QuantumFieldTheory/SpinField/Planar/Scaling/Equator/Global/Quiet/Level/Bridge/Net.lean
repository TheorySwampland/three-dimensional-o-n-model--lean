module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Bridge.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Bridge.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Bridge.Draw
import Mathlib.Tactic.Linarith

/-! The common exterior contributes a single fixed algebra to
the profile sweep. The filled rim and the two pieces obtained
by deleting it generate the same algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge

open Set Real Biarc Wing
open Strong.Hinge (arc arc_open)
open Strong.Opening (union_net)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open Refined.Cell (Seam rim_inter rim_union)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {f : Frame} {a b c R l s t T C : ℝ}

local notation "𝓜" => planeNet G.net

theorem profile_rim (m : Seamless 𝓜) (hr : Corner.Rotations G ξ)
    (f : Frame) (s : ℝ) : Seam 𝓜 (frontier (profile f s)) :=
  rim_union m (f.score_rim m hr (-8) 0) (rim_inter m (gate_rim m hr f 0)
    (f.score_rim m hr s 0))

theorem region_rim (m : Seamless 𝓜) (hr : Corner.Rotations G ξ)
    (f : Frame) (R a c s : ℝ) : Seam 𝓜 (frontier (region f R a c s)) :=
  rim_union m (rim_inter m (f.disk_rim m hr R) (profile_rim m hr f s))
    (rim_inter m (f.score_rim m hr c 0)
      (rim_union m (f.outside_rim m hr R) (profile_rim m hr f a)))

def far (f : Frame) (R c : ℝ) := arc f c ∩ f.outside R

theorem far_open (f : Frame) (R c : ℝ) : IsOpen (far f R c) :=
  (arc_open _ _).inter (f.outside_open _)

theorem region_net (m : Seamless 𝓜) (hr : Corner.Rotations G ξ) (hs : a ≤ s) :
    𝓜 (region f R a c s) = join (𝓜 (f.disk R ∩ profile f s)) (𝓜 (far f R c)) := by
  refine le_antisymm ?_ (join_le.mpr ⟨m.planar.isotone subset_union_left,
    m.planar.isotone (fun _ h => .inr ⟨h.1,.inl h.2⟩)⟩)
  rw [(f.chord_seam m hr R).unbounded m (region_open _ _ _ _ _),
    ← union_net m ((f.disk_open R).inter (profile_open f s)) (far_open _ _ _)]
  apply m.planar.isotone
  intro z hz
  rcases lt_or_gt_of_ne (show ‖stereo z-f.base‖ ≠ R from hz.2) with h|h
  · exact .inl ⟨h,(region_inside hs h).mp hz.1⟩
  exact .inr ⟨(hz.1.resolve_left (fun hh => h.not_ge (le_of_lt hh.1))).1,h⟩

def advance (f : Frame) (R a b c l : ℝ) :=
  atCut f (region f R a c a) (region f R a c b) (-l)

def gain (x : H) (M : Set ℂ → VonNeumannAlgebra H) (f : Frame) (R a b c : ℝ) :=
  chargeAt x (M (region f R a c a)) (M (region f R a c b)) (M (probe f R))

theorem profile_tail (hp : (a,b) ∈ sample)
    (hR : R ∈ Ioc (0:ℝ) (1/10^80)) (hl : l ∈ Ioc (0:ℝ) (R/4))
    (hf : ‖f.base-north‖ ≤ 1/10^40) (hg : ‖f.normal-triple 0 1 0‖ ≤ 1/100) (c : ℝ) :
    Tail f a b R l (region f R a c a) (region f R a c b) (probe f R) := by
  have ha : a ∈ Icc (-5:ℝ) (-4) := hp.1
  have hb : b ∈ Icc (-1:ℝ) (-(1/2)) := hp.2
  have hs : a < b := by linarith only [ha.2,hb.1]
  have hd : -8 ≤ a := by linarith only [ha.1]
  exact ⟨hR,hl,hf,hg,(sample_inside hp).1,(sample_inside hp).2.1,hs,
    region_mono _ _ _ _ hs.le,region_disjoint hs.le,fun _ => region_diff,
    fun _ => region_gate hd le_rfl,fun _ => region_gate hd hs.le,probe_disjoint f R⟩

theorem gain_bound [TopologicalSpace.SeparableSpace H]
    (g : Setting G ξ T C) (hp : (a,b) ∈ sample) (hR : R ∈ Ioc (0:ℝ) (1/10^80))
    (hl : l ∈ Ioc (0:ℝ) (R/4)) (hf : ‖f.base-north‖ ≤ 1/10^40)
    (hg : ‖f.normal-triple 0 1 0‖ ≤ 1/100) (c : ℝ)
    {v : ℕ → ℝ} (hv : ArmBills (ξ T) 𝓜 t l C (a,b) v) :
    gain (ξ T) 𝓜 f R a b c ≤
      chargeAt (ξ T) (𝓜 (region f R a c a)) (𝓜 (advance f R a b c l)) (𝓜 (probe f R)) +
        Wing.cost v := by
  obtain ⟨_,_,⟨q⟩⟩ := g.source
  have m : Seamless 𝓜 := ⟨q.planar,q.circles⟩
  have h := profile_tail hp hR hl hf hg c
  have hi : region f R a c a ⊆ advance f R a b c l := subset_union_left
  refine (chargeAt_subadditive g.vacuum.unit (q.planar.locality h.apart)
    (q.planar.isotone hi) (q.planar.isotone (stage_subset h.mono))).trans (add_le_add le_rfl ?_)
  exact h.price g (region_open _ _ _ _ _) (region_open _ _ _ _ _)
    (region_rim m g.rotations _ _ _ _ _) (region_rim m g.rotations _ _ _ _ _) hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge
end
