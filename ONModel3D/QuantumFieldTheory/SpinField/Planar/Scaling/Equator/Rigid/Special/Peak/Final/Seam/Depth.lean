module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Shared
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Exchange.Seam
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A unit clock step changes the logarithmic scale by at most one on every deep visit. -/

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

theorem next_upper {β : ℝ} (hβ : 0 < β) (hl : 0 ≤ L) (hj : 1 ≤ (j:ℝ)) :
    scale β L R (j+1:ℕ) ≤ scale β L R j + 1 := by
  have he : ((j+1:ℕ):ℝ) = j+1 := by push_cast; rfl
  rw [scale,scale,he]
  have ha := min_le_left (((j:ℝ)+1)^(β+β)) (min ((j:ℝ)+1-L) (R-((j:ℝ)+1)))
  have hh := min_le_right (((j:ℝ)+1)^(β+β)) (min ((j:ℝ)+1-L) (R-((j:ℝ)+1)))
  have hb := hh.trans (min_le_left ..)
  have hc := hh.trans (min_le_right ..)
  rw [← sub_le_iff_le_add]
  refine le_min ?_ (le_min (by linarith only [hb]) (by linarith only [hc]))
  rcases le_total (β+β) 1 with h|h
  · have ht := Real.rpow_add_le_add_rpow (Nat.cast_nonneg j) zero_le_one
      (add_pos hβ hβ).le h
    rw [one_rpow] at ht
    linarith only [ha,ht]
  have ht := Real.rpow_le_rpow_of_exponent_le hj h
  rw [Real.rpow_one] at ht
  linarith only [hb,hl,ht]

theorem adjacent (hz : s₀.Valid z) (hm : 100 ≤ s₀.depth z.L z.R z.j) :
    let M := s₀.depth z.L z.R z.j
    s₀.depth z.L z.R (z.j+1) ∈ Icc (99/100*M) (101/100*M) := by
  have ht : s₀.depth z.L z.R z.j ≤ (z.j:ℝ) :=
    (min_le_right ..).trans ((min_le_left ..).trans (sub_le_self _ hz.2.1))
  have hl := Peak.Exchange.next_scale s₀.initial.A.power z.L z.R z.j
  have hu := next_upper (R := z.R) s₀.initial.A.power hz.2.1
    (by linarith only [ht,hm] : 1 ≤ (z.j:ℝ))
  unfold Scene.depth at hm ⊢
  constructor <;> linarith only [hm,hl,hu]

theorem eventual_depth (s₀ : Scene hν hS hp) {P : ℝ → Prop}
    (he : ∀ᶠ t in atTop, P t) : s₀.Late (fun z => P (s₀.depth z.L z.R z.j)) := by
  apply late
  apply s₀.deep
  intro z hz ht _
  exact (Peak.Curvature.tendsto_atStep hz ht).eventually he

theorem measured (hz : s₀.Valid z) (hm : 0 ≤ s₀.depth z.L z.R z.j) :
    s₀.size z ≤ s₀.R.K+2 := by
  have hh := Selection.Speed.exponential_le hz.1.1.le s₀.signal.nonneg s₀.signal.bound z.j
  have he : Selection.Speed.error s₀.initial.A.β z.j ≤ 1 :=
    exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hb : Peak.boundary z.ν z.L z.R z.j ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz.1.1.le)
      (hm.trans (min_le_right ..)))
  unfold Scene.size Peak.amplitude Peak.sigma
  linarith only [hh,he,hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
