module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Stride
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Sum the prices along a single arm. The terminal step uses
continuity from within for an increasing family of open regions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing

open Real Metric Set Filter Biarc Loop.Time
open Pivot.Tent (Budget window)
open Refined.Cell (Seam)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H} {ξ : ℝ → H}
    {T C w l t u a b e a' x y : ℝ} {N U : Set ℂ} {f k j : Frame} {p : ℝ × ℝ}

local notation "𝓜" => planeNet G.net

structure Sweep (G : Ground H) (f : Frame) (N U : Set ℂ) (w : ℝ) : Prop where
  lower : IsOpen N
  upper : IsOpen U
  bound : Bornology.IsBounded U
  mono : N ⊆ U
  inner : Seam (planeNet G.net) (frontier N)
  outer : Seam (planeNet G.net) (frontier U)
  base : f.base = north
  normal : f.normal = triple 0 1 0

omit [TopologicalSpace.SeparableSpace H] in
theorem Journey.sweep (h : Journey f p w l) (s : Setting G ξ T C) :
    Sweep G f (Journey.old f p w) (Journey.fresh f p w l) w := by
  obtain ⟨_,_,⟨q⟩⟩ := s.source
  obtain ⟨hi,hj⟩ := h.seams ⟨q.planar,q.circles⟩ s.rotations
  exact ⟨h.old_open,h.new_open,h.bound,h.mono,hi,hj,h.north,h.direction⟩

namespace Arm

variable (h : Arm f k a b w e N U) (s : Setting G ξ T C)
    (m : Sweep G f N U w) (hj : End f j a' w (-e))
    (hx : x ∈ Ico (start w) 0) (hy : start w ≤ y)
include h s m hj hx hy

theorem step (n : ℕ) (ht : t ∈ Icc (10^16*scale x n) Pivot.Tent.arm)
    (ha : Amount (ξ T) 𝓜 t (scale x n) C a u)
    (hb : Amount (ξ T) 𝓜 t (scale x n) C b u) :
    chargeAt (ξ T) (𝓜 (stage k j (cutoff x n) y N U))
      (𝓜 (stage k j (cutoff x (n+1)) y N U)) (𝓜 (f.disk w)).commutant ≤
        ENNReal.ofReal (9*u) := by
  obtain ⟨_,_,⟨q⟩⟩ := s.source
  have hn := cutoff_mem hx n
  have hd := h.local_data hn m.base m.normal ha.nonzero hb.nonzero
  have he := cutoff_short hx.2 n
  exact (hd.readout q s.vacuum s.rotations s.line s.circles s.pos s.uniform
    (hb.budget ha ht) (h.slice hn hy hj he)
    (stage_open m.lower m.upper _ _ _ _) (stage_open m.lower m.upper _ _ _ _)
    (m.bound.subset (stage_subset m.mono))
    (stage_rim ⟨q.planar,q.circles⟩ s.rotations m.inner m.outer _ _ _ _)
    (stage_mono _ _ _ _ _ (cutoff_mono hx.2 (Nat.le_succ n)))
    ((stage_subset m.mono).trans h.outside)
    (h.frame.window_inside (full_range h.frame.radius.1 hn)) (h.added hn he)).trans
      (hb.bound (scale_pos hx.2 n))

theorem price {v : ℕ → ℝ}
    (hp : ∀ n, t ∈ Icc (10^16*scale x n) Pivot.Tent.arm ∧
      Amount (ξ T) 𝓜 t (scale x n) C a (v n) ∧ Amount (ξ T) 𝓜 t (scale x n) C b (v n)) :
    chargeAt (ξ T) (𝓜 (stage k j x y N U)) (𝓜 (stage k j 0 y N U))
      (𝓜 (f.disk w)).commutant ≤ ∑' n, ENNReal.ofReal (9*v n) := by
  obtain ⟨_,_,⟨q⟩⟩ := s.source
  let A := fun n => stage k j (cutoff x n) y N U
  have ha : Monotone A := (stage_mono k j y N U).comp (cutoff_mono hx.2)
  have he : ⋃ n, A n = stage k j 0 y N U :=
    stage_union (fun n => (cutoff_negative hx.2 n).le)
      (fun z hz => ((cutoff_tendsto x).eventually (lt_mem_nhds hz)).exists)
  have hz (u : ℝ) : Apart (𝓜 (stage k j u y N U)) (𝓜 (f.disk w)).commutant := by
    rw [Apart,VonNeumannAlgebra.commutant_commutant]
    exact q.planar.isotone ((stage_subset m.mono).trans h.outside)
  refine Pivot.open_charge ⟨q.planar,q.circles⟩ s.vacuum.unit ha
    (fun _ => stage_open m.lower m.upper _ _ _ _) he
    (stage_mono _ _ _ _ _ hx.2.le) (hz _) ?_
  intro n
  have hi : (𝓜 (stage k j x y N U)) = 𝓜 (A 0) := by simp only [A,cutoff_zero]
  rw [hi]
  refine (Tip.partition (P := fun i => 𝓜 (A i)) (n := n) s.vacuum (hz _)
    (fun i _ => q.planar.isotone (ha (Nat.le_succ i)))).trans ?_
  refine (Finset.sum_le_sum (g := fun i => ENNReal.ofReal (9*v i)) (fun i _ =>
    h.step s m hj hx hy i (hp i).1 (hp i).2.1 (hp i).2.2)).trans ?_
  exact sum_le_tsum _

end Arm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing
end
