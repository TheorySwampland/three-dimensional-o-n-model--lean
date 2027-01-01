module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Mesh.Shift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Price a single off-grid displacement before summing either tensor index.
The loss in the small aperture is polynomial, while the mesh gain is quadratic. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Insertion (Frame PositiveSource CompactSource cut cut_mem cut_one cut_zero)
open Rigid.Special.Source.Insertion (bulk cov)
open scoped Topology

variable {F : Frame} {a : Velocity} {x y o : Point 2} {i : Fin 3}
    {f ω : Point 2 → ℝ} {B L D u v r M K H : ℝ}

open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.LatticeMaximalCorrelation (shift_sub)
open Selection.Observation.Estimate.Discrete (Raw)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Rigid.Special.Source.Insertion (point_bounded)

variable {ν : State} {g : Gauge F.ν B} {c : Costs F.ν}
    {U : Raw} {z : Site} {d b e A : ℝ} {X Y : Observable}

open Rigid.Special.Source.Insertion (mean_smul mean_sub mean_add Density)
open Rigid.Special.Source.Lattice (siteAt site_measurable cell_change)
variable {Z : Observable} {ι : Type} {S T : Point 2 → Observable}

open Selection.Speed (spacing)
open Construction.Displacement (step)
open QFTInfra.LatticeMaximalCorrelation renaming shift → translateMark

variable {I : Finset Site} {j : Fin 3} {w : Site} {χ : Site → ℝ}

open Insertion (cut_scale cut_smooth cut_compact Edge)
variable {p q v₀ : Point 2} {C J : ℝ}

open Equator.Quiet.Profile.Price (Exponential envelope Hole)
open Insertion (Pricing expense)
variable {P : Pricing F.ν B} {G : Point 2 → ℝ} {q₀ : Hole}

structure Mesh (F : Frame) (u K : ℝ) : Prop where
  edge : Edge K
  mixed : Mixed K
  large : 1 ≤ K
  fine : 128 ≤ u*exp F.t
  small : 4*(K/u*meshSize F) ≤ 1

def meshFactor (F : Frame) (u K : ℝ) := 4*(K/u*meshSize F)

theorem Mesh.factor (h : Mesh F u K) (hu : 0 < u) : meshFactor F u K ∈ Ioc (0:ℝ) 1 :=
  ⟨by
    have hk := h.large
    have he := mesh_pos F
    unfold meshFactor
    positivity,h.small⟩

theorem Mesh.jump (h : Mesh F u K) (hu : 0 < u) (hf : PositiveSource f B)
    (w : Site) (hz : ‖z‖ ≤ 1) :
    Perturbation F u w (Ward.jump F u w z f) B (meshFactor F u K) := by
  refine ⟨h.factor hu,jump_compact hf.toCompactSource _ _ _ _,fun x => ?_,jump_annular hu h.fine hz⟩
  exact (jump_le (w := w) hf h.edge (zero_lt_one.trans_le h.large) hu hz x).trans_eq
    (by unfold meshFactor; ring)

theorem Mesh.rounding (h : Mesh F u K) (hu : 0 < u) (hf : PositiveSource f B)
    (w : Site) (hz : ‖z‖ ≤ 1) :
    Perturbation F u w (rounded F u w z f - Ward.jump F u w z f) B ((meshFactor F u K)^2) := by
  have he := h.factor hu
  have hc := hf.toCompactSource
  refine ⟨⟨pow_pos he.1 _,pow_le_one₀ he.1.le he.2⟩,(rounded_compact hc ..).sub
    (jump_compact hc ..),fun x => ?_,
    (rounded_annular hu h.fine hz).sub (jump_annular hu h.fine hz)⟩
  have hk := zero_lt_one.trans_le h.large
  refine (rounded_le (w := w) hf h.mixed hk hu hz x).trans
    (mul_le_mul_of_nonneg_left ?_ ((hf.range x).1.trans (hf.range x).2))
  have hm := mesh_pos F
  unfold meshFactor
  calc
    _ = (K/u^2)*(meshSize F)^2 := by ring
    _ ≤ (4*K^2/u^2)*(meshSize F)^2 := by
      have hl : K ≤ 4*K^2 := by nlinarith only [h.large]
      gcongr
    _ = _ := by ring

def meshFee (P : Pricing F.ν B) (J u K : ℝ) :=
  P.A*(J/(u/128)^3)*(((meshFactor F u K)^2+(meshFactor F u K)^2)*(P.C+P.C))

theorem Mesh.price (h : Mesh F u K) (hr : F.Ready P (u/128)) (hs : 8*u ≤ 1)
    (hf : PositiveSource f B) {T : Count.Table} (ht : Insertion.Entries (exp F.t) (u/128) J T)
    (i j : Fin 3) (w : Site) (hz : ‖z‖ ≤ 1) :
    Paid (F.region w u) (F.site f)
      (shiftError F u w z f (translateMark w (T i j))) (meshFee (F := F) P J u K) := by
  have hu : 0 < u := by linarith only [hr.positive]
  have hc := hr.segment le_rfl le_rfl hr.small
  obtain ⟨_,hq⟩ := hc.fits le_rfl w (ht.scalar i j).bounded (ht.support i j)
  have hp := shiftError_paid (hq.mono (by linarith only [hu] : u/128 ≤ u/2))
    (hr.extend (by linarith only [hu]) hs) hf (h.jump hu hf w hz) (h.rounding hu hf w hz)
  refine hp.mono ?_
  unfold meshFee
  simp only [Hole.charge]
  have hc := P.field.positive
  have ha := P.wall.pos
  have hT : prediction (T i j) (Count.inner (exp F.t) (u/128)) ≤ J/(u/128)^3 :=
    (le_div_iff₀ (by positivity)).mpr ((mul_comm ..).le.trans (ht.price i j))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT ha.le) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
