module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Station
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Rise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Price a raised patch in a small frame. The larger frame is
fixed at the pole, so the only scale-dependent inputs are two
readings at each pivot and one display over the lower circle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Real Metric Set Biarc Loop.Time
open Strong.Hinge (arc Paid)
open Strong.Opening (frameCharge)
open Refined.Cell (Seam)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {f k o : Frame} {Y : Set Space} {p : Patch} {F : Set ℂ}
    {a b r s w d l g c C u v e α β κ t : ℝ}

theorem contains_pole (hr : ‖k.base-north‖ ≤ r) (hb : 3*r ≤ b) :
    ball 0 (2*r) ⊆ k.disk b := by
  intro z hz
  have hh := Strong.Chord.contract z 0
  rw [sub_zero,← axis_base 0] at hh
  have hu : ‖stereo z-north‖ < 2*r := hh.trans_lt (mem_ball_zero_iff.mp hz)
  rw [norm_sub_rev] at hr
  exact (norm_sub_le_norm_sub_add_norm_sub (stereo z) north k.base).trans_lt
    (by linarith only [hu,hr,hb])

structure Pair (p : Patch) (Y : Set Space) (F : Set ℂ) (f k : Frame)
    (a b r d s w α β : ℝ) : Prop where
  relay : Relay f k a b s
  first : Station p f Y a d s w α
  last : Station p k Y b d s w β
  upright : p.Upright
  small : r ∈ Ioc (0:ℝ) (1/1000)
  inner : f.disk a ⊆ F
  outer : F ⊆ ball 0 r
  pole : ‖k.base-north‖ ≤ r
  large : 3*r ≤ b
  within : stereo ⁻¹' Y ⊆ F
  apart : Disjoint (stereo ⁻¹' p.below) (stereo ⁻¹' Y)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {T : ℝ} {τ : ℕ → ℝ} {V : Filter Light.Index}
    {M : Set ℂ → VonNeumannAlgebra H} {x : H}

namespace Pair

variable (h : Pair p Y F f k a b r d s w α β)
include h

theorem direct (m : Seamless M) (hl : l ∈ Icc (0:ℝ) (1/10^16)) (hd : d ≤ l/4)
    (hg : 0 < g) (hg' : 10000000*g ≤ s) (C : ℝ)
    (hu : Paid x M (s/2) (4*g) (-α) u) (hv : Paid x M (s/2) (4*g) (-β) v) :
    Expansion x M C p.below Y F (ball 0 r) (fare l g d u C + fare l g d v C) :=
  ⟨f,k,a,b,l,s,g,α,β,d,d,u,v,h.relay,
    fun _ => h.first.direct m hl hd hg hg' hu,fun _ => h.last.direct m hl hd hg hg' hv,
    h.inner,(ball_subset_ball (by linarith only [h.small.1])).trans
      (contains_pole h.pole h.large),le_rfl⟩

theorem inverse (m : Seamless M) (hl : l ∈ Icc (0:ℝ) (1/10^16)) (hd : d ≤ l/4)
    (hg : 0 < g) (hg' : 10000000*g ≤ s) (C : ℝ)
    (hu : Paid x M (s/2) (4*g) α u) (hv : Paid x M (s/2) (4*g) β v) :
    Expansion x M C p.above Y F (ball 0 (2*r)) (fare l g d u C + fare l g d v C) :=
  ⟨opposite f,opposite k,a,b,l,s,g,-α,-β,d,d,u,v,h.relay.opposed_frames,
    fun _ => h.first.inverse m hl hd hg hg' hu,fun _ => h.last.inverse m hl hd hg hg' hv,
    h.inner,contains_pole h.pole h.large,le_rfl⟩

theorem nonempty (hy : (stereo ⁻¹' Y).Nonempty) :
    ((stereo ⁻¹' p.above) ∩ ball 0 (2*r)).Nonempty := by
  obtain ⟨z,hz⟩ := hy
  exact h.upright.above_nonempty h.small (mem_ball_zero_iff.mp (h.outer (h.within hz))).le
    (fun hh => disjoint_left.mp h.apart hh hz)

local notation "𝓜" => planeNet G.net

theorem price [TopologicalSpace.SeparableSpace H]
    (q : Lower.Source G τ V) (vx : Vacuum (ξ T))
    (hr : Corner.Rotations G ξ) (hL : Disk.Rotation.Line G ξ)
    (hc : Corner.Circles G)
    (hC : 0 ≤ C) (hU : Uniform (ξ T) 𝓜 C)
    (hy : IsOpen Y) (hn : (stereo ⁻¹' Y).Nonempty)
    (hf : IsOpen F) (hs : Seam 𝓜 (frontier F)) (hs' : Seam 𝓜 (frontier (stereo ⁻¹' Y)))
    (hl : l ∈ Icc (0:ℝ) (1/10^16)) (hd : d ≤ l/4)
    (hg : 0 < g) (hg' : 10000000*g ≤ s)
    (hu : Paid (ξ T) 𝓜 (s/2) (4*g) (-α) u) (hv : Paid (ξ T) 𝓜 (s/2) (4*g) (-β) v)
    (hu' : Paid (ξ T) 𝓜 (s/2) (4*g) α u) (hv' : Paid (ξ T) 𝓜 (s/2) (4*g) β v)
    (he : p.floor = Support.based o κ) (ha : -(3/4:ℝ) ≤ o.base 0)
    (hi : o.disk t ⊆ ball 0 r)
    (hw : ∀ z ∈ ((stereo ⁻¹' p.below) ∩ ball 0 r) ∪ (stereo ⁻¹' Y), z ∉ arc o κ →
      z ∈ o.disk (t/1000000) ∧ -e ≤ o.score κ (stereo z))
    (hp : Paid (ξ T) 𝓜 t e κ c) :
    frameCharge (ξ T) 𝓜 (stereo ⁻¹' p.below) F (stereo ⁻¹' Y) ≤
      (fare l g d u C + fare l g d v C) + ENNReal.ofReal c +
      (fare l g d u C + fare l g d v C) := by
  have m : Seamless 𝓜 := ⟨q.planar,q.circles⟩
  have hx := exterior_matrix m hc q.unit (show IsOpen (ball (0:ℂ) r) from isOpen_ball) isBounded_ball
    ⟨0,mem_ball_self h.small.1⟩
  have hz (U : Set ℂ) (ho : IsOpen U) (hu : U.Nonempty) : Cyclic (𝓜 U) G.vacuum := by
    obtain ⟨z,hz⟩ := hu
    obtain ⟨a,ha,hi⟩ := Metric.isOpen_iff.mp ho z hz
    obtain ⟨ht,-⟩ := hc z a ha
    exact (show Cyclic (𝓜 (ball z a)) G.vacuum from ht.1).mono (q.planar.isotone hi)
  refine enlarge q vx hr hL hz hC hU p.below_open p.above_open hy hf isOpen_ball
    isOpen_ball hs (Refined.Cell.disk m _ h.small.1) hs' h.within h.outer
    (ball_subset_ball (by linarith only [h.small.1])) h.apart (p.disjoint.preimage _)
    isBounded_ball (h.nonempty hn) (h.upright.push h.small)
    (h.direct m hl hd hg hg' C hu hv) (h.inverse m hl hd hg hg' C hu' hv') hx ?_ ha hi hw hp
  intro z hz
  left
  rw [he]
  exact hz.1

end Pair

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
