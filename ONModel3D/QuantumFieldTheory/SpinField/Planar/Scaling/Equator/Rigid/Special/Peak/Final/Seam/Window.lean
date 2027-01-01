module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Keep a single comparison disk inside both physical cutoffs while the clock advances. -/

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

theorem room_for (h : Range m n N) (hw : w = Window.shrink r.b₂ r.b r.b₄ r.b_f r.C M')
    (hρ : F.ρ = w.v^2) (ht : M' ≤ F.t) (hs : v ∈ Icc (0:ℝ) (4*m))
    (ho : 100*N ≤ M') (h₁ : 100*N ≤ r.b₂*M') (h₂ : 100*N ≤ r.b*M')
    (h₃ : r.b_f*M' ∈ Icc (99/100*N) (101/100*N)) :
    Space (rebase F v) (resize w v) n N := by
  have hm := h.large
  have hn := h.aperture
  have hN := h.radius
  have hi := h.tall
  refine ⟨?_,?_,?_,?_,?_⟩
  · change 20*N ≤ F.t + v
    linarith only [ht,hs.1,ho,hi]
  · simp only [rebase,hρ,hw,Window.shrink,← exp_natCast_mul,← exp_add,exp_le_exp]
    push_cast
    linarith only [h₂,hi,hs.1]
  · simp only [resize,hw,Window.shrink,← exp_add,exp_le_exp]
    linarith only [h₁,hs.1,hN,hi]
  · simp only [lower,resize,hw,Window.shrink,← exp_add,exp_le_exp]
    linarith only [hs.2,h₃.1,hn,hN,hm]
  have he : 4 ≤ exp m := by linarith only [exp_base hm]
  apply le_trans (mul_le_mul_of_nonneg_right he
    (by simp only [resize,hw,Window.shrink]; positivity : 0 ≤ (resize w v).f))
  simp only [upper,resize,hw,Window.shrink,← exp_add,exp_le_exp]
  linarith only [hs.1,h₃.2,hn,hN,hm]

theorem Order.space {E : Scheme ν} (h : Order s₀ r E)
    (hz : s₀.Valid z) (hm : 0 ≤ M) (ht : 100 ≤ r.b_x*M)
    (hd : s₀.depth z.L z.R z.j ∈ Icc (99/100*M) (101/100*M)) (hv : v ∈ Icc (0:ℝ) (4*(r.b_x*M))) :
    Space (rebase (s₀.frame r z.L z.R z.j) v) (resize (s₀.window r z.L z.R z.j) v)
      (power E*(r.b_x*M)) (r.b_f*M) := by
  have hf := h.range hm ht
  let M' := s₀.depth z.L z.R z.j
  have hj : M' ≤ z.j := (min_le_right ..).trans
    ((min_le_left ..).trans (sub_le_self _ hz.2.1))
  have hp : 0 ≤ r.b_f := by
    have h₁ : 0 ≤ power E := by linarith only [power_large E]
    exact (by have hh := h.center; positivity : 0 ≤ 1024*(power E*r.b_x)).trans h.field
  have hh : 0 ≤ M' := (mul_nonneg (by norm_num) hm).trans hd.1
  have ha : r.b_f*M' ∈ Icc (99/100*(r.b_f*M)) (101/100*(r.b_f*M)) := by
    constructor <;> linarith only [mul_le_mul_of_nonneg_left hd.1 hp,
      mul_le_mul_of_nonneg_left hd.2 hp]
  refine room_for (r := r) (M' := M') hf rfl rfl hj hv ?_ ?_ ?_ ha
  · linarith only [ha.1,mul_le_mul_of_nonneg_right h.small hh,hf.tall]
  · linarith only [ha.1,mul_le_mul_of_nonneg_right h.inner hh,hf.tall]
  linarith only [ha.1,mul_le_mul_of_nonneg_right h.width hh,hf.tall]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
