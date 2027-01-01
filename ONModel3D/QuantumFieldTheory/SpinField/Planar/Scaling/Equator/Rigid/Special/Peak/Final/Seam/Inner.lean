module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Tiny
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Ready
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Apply the short-distance estimate uniformly on the active part of the delay integral. -/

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

theorem inner_ready {E : Scheme ν} (h : Order s₀ r E)
    (hh : Ready s₀ r E z) (hm : M = s₀.depth z.L z.R z.j) (hc : 0 ≤ M)
    (ht : 100 ≤ r.b_x*M) (he : - (r.b_x*M) ≤ log (opening E))
    (hγ : 2*γ ≤ r.b_x) {σ : ℝ} (hσ : σ ∈ Icc (exp (-(2*(γ*M)))) (exp (2*(γ*M))))
    (hx : ‖x‖ ∈ Icc (exp (-(r.b_x*M))) 1)
    (hv : v ∈ Icc 0 (log (Source.Motion.D σ x))) :
    |k (s₀.frame r z.L z.R z.j) (s₀.window r z.L z.R z.j) v σ x| ≤
      max 1 |shortPrice E| * s₀.size z*(1+σ)^(1/4:ℝ)*‖x‖^(-(4:ℝ)) := by
  have hp := (exp_pos _).trans_le hσ.1
  have hj : 1+σ ≤ exp (4*r.b_x*M) := by
    have h₁ : Size (r.b_x*M) σ := (Size.of_nonneg hp.le hσ.2).grow
      (by linarith only [mul_le_mul_of_nonneg_right hγ hc])
    exact (Size.one.add h₁ (e := 4*r.b_x*M)
      (by linarith only [ht]) (by linarith only [ht])).le
  have hw := (tiny_time hp hx.2 hv.2).trans ((log_le_iff_le_exp (by positivity)).mpr hj)
  rw [hm] at hw
  have hi := hh.2 v ⟨hv.1,hw⟩
  have ha : 0 < s₀.size z := pos_of_mul_pos_left
    (show 0 < s₀.size z * exp (z.ν*v) from hi.chain.size) (exp_pos _).le
  have hb : (s₀.window r z.L z.R z.j).u ≤ opening E*‖x‖ := by
    have hr := h.range hc ht
    have hd := mul_le_mul_of_nonneg_right h.inner hc
    apply le_trans _ (mul_le_mul ((le_log_iff_exp_le (open_mem E).1).mp he)
      hx.1 (exp_pos _).le (open_mem E).1.le)
    simp only [Scene.window,Window.shrink,← hm,← exp_add,exp_le_exp]
    linarith only [hd,hr.radius,hr.aperture,ht]
  exact (tiny hi hp ha.le hh.1 ⟨(exp_pos _).trans_le hx.1,hx.2⟩ hb hv).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) ha.le) (by positivity)) (by positivity))

theorem inner (s₀ : Scene hν hS hp) : Delay.Inner s₀ := by
  obtain ⟨E,hE⟩ := readiness s₀
  have hl : limit s₀ E ≤ 1/1024 := (min_le_left ..).trans (min_le_left ..)
  refine ⟨limit s₀ E,⟨limit_pos ..,by linarith only [hl]⟩,1,le_rfl,fun r hr => ?_⟩
  have h := order hr le_rfl
  filter_upwards [Ioo_mem_nhdsGT (half_pos h.center)] with γ hγ
  have ht := (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id).const_mul_atTop h.center
  have hh : ∀ᶠ M : ℝ in atTop, 0 ≤ M ∧ 100 ≤ r.b_x*M ∧ -log (opening E) ≤ r.b_x*M :=
    (eventually_ge_atTop _).and ((ht.eventually_ge_atTop _).and (ht.eventually_ge_atTop _))
  refine ⟨max 1 |shortPrice E|,le_max_left ..,
    ((eventual_depth s₀ hh).and (hE hr le_rfl)).mono ?_⟩
  rintro z _ ⟨⟨hm,ht,he⟩,hh⟩ M σ hσ x hx v hv
  exact inner_ready h hh rfl hm ht (by linarith only [he])
    (by linarith only [hγ.2]) hσ hx hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
