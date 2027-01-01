module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Reflected
import Mathlib.Tactic.Positivity

/-! Discharge the doubled finite recurrence by descending the
physical pressure stack. At each generation both charges and both
counts are carried to the next pair of portions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical

open Spherical.Pressure
open Real (exp)
variable {V : ℕ → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {N K j n : ℕ} {R C L u H A q : ℝ} {b : Domain V N R C L} {x : ∀ i, V i}


set_option maxHeartbeats 1400000 in
theorem Path.retained (s : Path b x K u H A) (hH : 0 ≤ H) (hx : ‖x N‖ ≤ R+R)
    (hj : j ≤ N) {P U : Portion (b.layer j)} {φ : Pair (b.layer j)}
    (h : s.fitting j P U φ q) (hP : P.roots.card ≤ n) (hU : U.roots.card ≤ n)
    (hq : 0 ≤ q) :
    Retained (Cap.scalar b.tower x) K N u (terminal H A) j n q
      (φ (partition (b.layer j) (x j) P) (partition (b.layer j) (x j) U)) := by
  generalize hn : N-j = m
  induction m using Nat.strong_induction_on generalizing j n q with
  | ind m ih =>
    rcases hj.eq_or_lt with h₀|hj
    · subst j
      exact last hH hq hx (s.endBound h)
    let t := s.step j hj
    refine Retained.visit (P := P.roots) (P' := U.roots) (D := P.domain) (D' := U.domain)
      (V := (b.layer j).graph (x j)) (V' := (b.layer j).graph (x j))
      (W := output (b.step j hj) (x j)) (W' := output (b.step j hj) (x j)) t.stage φ
      (t.first (s.left hj h)) (fun e => t.second e (s.right hj h e)) hj hq
      (pressure_eq s hj) (Real.exp_pos _).le P.inside (t.missed (P := P)) hP
      U.inside (t.missed (P := U)) hU ?_

    intro e f
    obtain ⟨ψ,hd,hψ⟩ := s.parent hj h e f
    rw [Step.decode _ hd]
    have h₁ : e.occupied.card ≤ n+e.cost+f.cost := (e.size hP).trans (Nat.le_add_right ..)
    have h₂ : f.occupied.card ≤ n+e.cost+f.cost := (f.size hU).trans
      (Nat.add_le_add_right (Nat.le_add_right ..) _)
    exact ih (N-(j+1)) (by omega) (j := j+1) (n := n+e.cost+f.cost) hj hψ h₁ h₂
      (mul_nonneg (mul_nonneg hq e.positive) f.positive) rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied
end

/-! Use the very same tuned micro-trial for the physical partition
and the two occupied exteriors. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical

open Spherical.Pressure (Schedule Prefix Domain Micro Tuned)
open Real (exp)
open Critical
variable {V : ℕ → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {I : Type} [Fintype I]
    {a : Schedule} {p : Prefix a} {m n N R K : ℕ} {X H u C Z A : ℝ}
    {b : Domain V N a.r p.C a.L} {y : ∀ i, V i} {x : F}
    {G : Observation.Grid m I} {Q : FieldLaw 2} {f : Micro F b.tower G Q}
    {P U : Portion (b.layer 0)} {φ : Pair (b.layer 0)}

set_option maxHeartbeats 850000 in
def Path.pairing (s : Path b y K u H A) (h : Tuned f x y)
    (hz : G.polynomial Q (f.read x) = Z)
    (hH : 0 < H) (hu : 0 ≤ u) (hk : 8*K*u ≤ 1)
    (hn : (n:ℝ) ≤ C*Energy.volume R) (hb : terminal H A ≤ exp (C*Energy.volume R))
    (hf : s.fitting 0 P U φ 1) (hP : P.roots.card ≤ n) (hU : U.roots.card ≤ n)
    (hX : φ (partition (b.layer 0) (y 0) P) (partition (b.layer 0) (y 0) U) = (X:ℂ)) :
    Cap.Pairing Z X C R := by
  have hx := (h.bound N le_rfl).1.trans (le_add_of_nonneg_right p.radius.le)
  have hv := s.retained hH.le hx (Nat.zero_le N) hf hP hU zero_le_one
  rw [hX] at hv
  exact Pairing.of_tuned h hz (by unfold terminal; positivity) hu hk hn hb (Seam.single (by unfold terminal; positivity) hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied
end
