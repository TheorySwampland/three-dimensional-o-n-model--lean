module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Ready
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Align the full active annulus for every intermediate time of the endpoint integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open Selection.Speed (spacing)
open QFTInfra.Foundation (Point radius)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {F G : Frame} {X Y : Observable} {u v t s a b c d L R : ℝ} {w : Window}
    {x y : Point 2} {z : Site} {f g ω ψ : Point 2 → ℝ}

open Selection.Observation.Estimate.Discrete (Raw tensor vector vector_sub)
open WallFilter (grad_sub)
open WallFilter.Lattice (pair_sub)
open Equator.Quiet.Profile.Insertion (Entries Edge)
variable {U V : Raw} {M K H : ℝ}

open Peak.Wall (terminal)
open Selection.Observation.Estimate.Discrete.Change.Coarse (trajectory)
open Stress.Fixed.Construction.Mesh
open WallFilter.Linear
open scoped Topology
variable {ν : Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

open Peak (Sample)
open Peak.Curvature (atStep scale)
variable {r : Rates} {j : ℕ} {q : Sample}

variable {δ C₀ γ N M' m n a q₀ c k₀ C B : ℝ} {s₀ : Scene hν hS hp} {z : Sample}

def Matched (F G : Frame) (w w' : Window) (m : ℝ) :=
  ∀ σ ∈ Icc (exp (-m)) (exp m), ∀ v ∈ Icc (0:ℝ) (3*m),
    |P F w (v+1) σ - P G w' v σ| ≤ exp (-(40*m)) ∧
    ∀ x : Point 2, ‖x‖ ∈ Icc (exp (-m)) (exp m) →
      |k F w (v+1) σ x-k G w' v σ x| ≤ exp (-(40*m))

theorem wide_enough (hm : 100 ≤ m) :
    10^8*exp (-(2*m)) ≤ exp (-m) := by
  have hi : 10^8 ≤ exp m := by
    have he := add_one_le_exp (m/8)
    have ht : 10 ≤ exp (m/8) := by linarith only [he,hm]
    refine (pow_le_pow_left₀ (by norm_num) ht 8).trans_eq ?_
    rw [← exp_natCast_mul]
    push_cast
    ring_nf
  exact (mul_le_mul_of_nonneg_right hi (exp_pos _).le).trans_eq (by rw [← exp_add]; ring_nf)

theorem matched {E : Scheme ν} (h : Order s₀ r E) (hz : s₀.Valid z)
    (hf : Ready s₀ r E z) (hg : Ready s₀ r E {z with j := z.j+1})
    (he : M = s₀.depth z.L z.R z.j) (hm : 100 ≤ M) (ht : 100 ≤ r.b_x*M)
    (hc : Size (r.b_x*M) (s₀.R.K+2)) (hK : Size (r.b_x*M) K)
    (hs : Supply E (r.b_x*M) k₀ B C)
    (hp₀ : Paired (rebase (s₀.frame r z.L z.R z.j) 1) (s₀.frame r z.L z.R (z.j+1))
        (s₀.initial.g.margin*M) K) :
    Matched (s₀.frame r z.L z.R z.j) (s₀.frame r z.L z.R (z.j+1))
      (s₀.window r z.L z.R z.j) (s₀.window r z.L z.R (z.j+1)) (r.b_x*M) := by
  intro σ hσ v hv
  have hm' : 0 ≤ M := by linarith only [hm]
  have hd := h.range hm' ht
  have hv₀ : v ∈ Icc (0:ℝ) (4*(r.b_x*M)) :=
    ⟨hv.1,by linarith only [hv.2,ht]⟩
  have hv₁ : v+1 ∈ Icc (0:ℝ) (4*(r.b_x*M)) :=
    ⟨by linarith only [hv.1],by linarith only [hv.2,ht]⟩
  have hx := adjacent hz (he ▸ hm)
  rw [← he] at hx
  have hl := eligible h hz hf hm' ht (by rw [← he]; constructor <;> linarith only [hm])
    hv₁ (by rw [← he]; linarith only [hv₁.2]) hs.schedule hc
  have hr := eligible h (z := {z with j := z.j+1}) hz hg hm' ht hx hv₀
    (by dsimp only; linarith only [hv.2,ht,mul_le_mul_of_nonneg_left hx.1 h.center.le])
    hs.schedule hc
  obtain ⟨ha,hb,hi⟩ := shared hd hp₀ (mul_le_mul_of_nonneg_right h.cost hm') hK hv₀
  obtain ⟨h₁,h₂⟩ := compare hd hl hr hs rfl ha hb hi hσ
  simp only [P_rebase,zero_add] at h₁
  refine ⟨h₁,fun x hx => ?_⟩
  have hu : exp (r.b_x*M) ≤ lower (r.b_f*M) := exp_le_exp.mpr
    (by linarith only [hd.aperture,hd.radius,ht])
  simpa only [k_rebase,zero_add] using h₂ x ((wide_enough ht).trans hx.1) (hx.2.trans hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
