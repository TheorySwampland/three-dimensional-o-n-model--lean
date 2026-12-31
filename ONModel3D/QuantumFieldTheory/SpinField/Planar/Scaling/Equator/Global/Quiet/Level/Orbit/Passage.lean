module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Aperture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The lower and upper regions are clipped together, so that the
added set stays in the same central disk. The outer tests are held
fixed while the tangent disks increase. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit

open Set Metric
open Refined.Cell (Seam rim_inter rim_union)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.Isolated (inner_increasing planeNet_openLimit)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {x : H} {Z : VonNeumannAlgebra H}
    {c : ℂ} {N U E : Set ℂ} {s e C : ℝ}

local notation "𝓜" => planeNet G.net

structure Passage (M : Set ℂ → VonNeumannAlgebra H) (N U : Set ℂ)
    (Z : VonNeumannAlgebra H) (c : ℂ) (s : ℝ) : Prop where
  pos : 0 < s
  first : IsOpen N
  last : IsOpen U
  lower : N ⊆ U
  rim : Seam M (frontier N)
  central : U \ closure N ⊆ closedBall c (6*s)
  apart : Apart (M U) Z

namespace Passage

variable (p : Passage (planeNet G.net) N U Z c s)
include p

theorem clip (m : Seamless 𝓜) (ho : IsOpen E) (hs : Seam 𝓜 (frontier E)) :
    Passage 𝓜 (N ∩ E) (U ∩ E) Z c s := by
  refine ⟨p.pos,p.first.inter ho,p.last.inter ho,inter_subset_inter_left _ p.lower,
    rim_inter m p.rim hs,?_,p.apart.mono (m.planar.isotone inter_subset_left) le_rfl⟩
  intro z hz
  refine p.central ⟨hz.1.1,fun h => hz.2 ?_⟩
  rw [inter_comm]
  exact ho.inter_closure ⟨hz.1.2,h⟩

theorem round (m : Seamless 𝓜) (hr : Corner.Rotations G ξ) (v : Vacuum x)
    (he : |e| = 1) (h : Shoulder N c 1 s e)
    (hh : ∀ A : Set ℂ, IsOpen A → (∀ z ∉ A, z ∈ closure (aperture c s e)) →
      Passage 𝓜 (N ∩ A) (U ∩ A) Z c s →
      Nonempty (Strong.Edge.Shoulder (N ∩ A) c 1 s e) →
      chargeAt x (𝓜 (N ∩ A)) (𝓜 (U ∩ A)) Z ≤ ENNReal.ofReal C) :
    chargeAt x (𝓜 N) (𝓜 U) Z ≤ ENNReal.ofReal C := by
  rcases h with h|⟨a,b,ha,hb,hline⟩
  · simpa only [inter_univ] using hh univ isOpen_univ
      (fun _ h => (h trivial).elim) (by simpa only [inter_univ] using p)
      (by simpa only [inter_univ] using h)
  let R (n : ℕ) := 1000*s+n
  let A (n : ℕ) := Bend.mask c s e a b (R n)
  have hbend (n : ℕ) : Bend s a b (R n) :=
    ⟨p.pos,ha,hb,le_add_of_nonneg_right (Nat.cast_nonneg _)⟩
  have ha' (n : ℕ) : IsOpen (A n) := Bend.mask_open c s e a b (R n)
  have hf := aperture_rim m hr c s he
  have hmask (n : ℕ) : Seam 𝓜 (frontier (A n)) := by
    apply rim_union m
    · rw [frontier_compl]
      exact hf.mono m frontier_closure_subset isClosed_frontier
    exact Refined.Cell.disk m _ ((hbend n).length.trans_le (Bend.large_radius _ _))
  have hmono : Monotone (fun n => U ∩ A n) := by
    intro i j hij
    have hm : R i ≤ R j := add_le_add le_rfl (Nat.cast_le.mpr hij)
    exact inter_subset_inter_right _ (union_subset_union Subset.rfl
      (Bend.region_mono (hbend i).length hm))
  have heq : 𝓜 U ≤ 𝓜 (⋃ n, U ∩ A n) := by
    rw [(p.rim.union hf).unbounded m p.last]
    refine m.planar.isotone ?_
    intro z hz
    by_cases ho : z ∈ closure (aperture c s e)
    · have hi : z ∈ aperture c s e :=
        interior_subset (by_contra fun hn => hz.2 (.inr ⟨ho,hn⟩))
      have hc : z ∈ closure N := by
        by_contra hn
        have hd := mem_closedBall.mp (p.central ⟨hz.1,hn⟩)
        linarith only [hd,aperture_far he ho,p.pos]
      have hn : z ∈ N := interior_subset (by_contra fun hw => hz.2 (.inl ⟨hc,hw⟩))
      obtain ⟨n,hn'⟩ := Bend.reaches p.pos ((hline z (aperture_band p.pos hi)).mp hn)
      exact mem_iUnion.mpr ⟨n,hz.1,.inr hn'⟩
    exact mem_iUnion.mpr ⟨0,hz.1,.inl ho⟩
  refine Pivot.charge_inner (R := fun n => 𝓜 (N ∩ A n)) (S := fun n => 𝓜 (U ∩ A n))
    v.unit (fun _ => m.planar.isotone inter_subset_left) ?_
    (p.apart.mono (m.planar.isotone p.lower) le_rfl) p.apart ?_
  · exact inner_increasing (fun _ _ hij => m.planar.isotone (hmono hij))
      (fun _ => m.planar.isotone inter_subset_left)
      (fun B hB => heq.trans (planeNet_openLimit G.net _ hmono
        (fun n => p.last.inter (ha' n)) B hB)) x
  exact fun n => hh (A n) (ha' n) (fun _ => Bend.outside)
    (p.clip m (ha' n) (hmask n)) ((hbend n).masked he hline)

end Passage
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit
end
