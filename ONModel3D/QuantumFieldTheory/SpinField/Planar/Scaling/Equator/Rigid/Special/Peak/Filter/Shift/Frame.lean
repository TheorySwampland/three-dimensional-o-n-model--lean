module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Shift.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Plate.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Physical.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Reading
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Physical horizontal translations have exact representatives on the
turned lattice frame, with the two coordinates exchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Shift

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Stress.Fixed (Observable IsBoundedObservable)
open Equator.Plane (place)
open Equator.Plane.Bridge (Config place_zero)
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane (Whole Hilbert nested_le toWhole family)
open Axis.Dilation
open Axis.Purity (carry carry_ae back_preserving)
open Planar.Recovery.Plane.Cone (spatial_ae)
open Planar.Recovery.Plane.Cone.Position (transport ride offset)
open UniqueCFT.Entropy
open Thermal.Exclusion.Detection
open Thermal.Exclusion.Detection.Mixing (borel borel_zero)
open Thermal.Exclusion.Detection.Positive.Cross (Space)
open Thermal.Exclusion.Wall (vacuum)
open scoped Topology ComplexConjugate

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)

open Planar.Recovery.Plane.Cone.Position (motion motion_vector displacement halfSteps)
open Planar.Recovery.Plane.Cone.Physical (translation translation_plane embed_shift)
open UniqueCFT.Geometry.Wedge (Translation)
open UniqueCFT.Geometry.Pulse (plane)
open Axis.Purity (chosen chosen_spec reading_close wholes toWhole_real Realizes frame)
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Stress.Fixed.Construction.Displacement (step)
open Equator.Peak.Wall
open QFTInfra.LatticeMaximalCorrelation renaming shift → slide

def tangent (k : Fin 3) : ℂ := ![Complex.I,1,0] k

def Sliding {P : Fiber} {u : Filter ℕ} (C : Frame P u) (N : ℕ → ℕ)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (j : P.E → H) (M : Translation H) : Prop :=
  ∀ k : Fin 3, k ≠ 2 → ∀ δ > (0:ℝ), ∃ m : ℕ → ℕ,
    Tendsto (fun n => (m n:ℝ)/N n) u (𝓝 δ) ∧ ∀ z, ∃ w, j w = M.op (δ • plane (tangent k)) (j z) ∧
    Tendsto (fun n => dist (row (m n • step k) (C.lift n z)) (C.lift n w)) u (𝓝 0)

section Generic

variable {P : Fiber} {u : Filter ℕ} {C : Frame P u} {N : ℕ → ℕ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {j : P.E → H} {M : Translation H} {X : ℕ → Observable} {x : H} {s δ : ℝ} {k : Fin 3}

theorem Sliding.read (h : Sliding C N j M) (hk : k ≠ 2) (hδ : 0 < δ)
    (hb : ∀ᶠ n in u, IsBoundedObservable (X n))
    (hx : Width.Reading C N j X s x) :
    ∃ m : ℕ → ℕ, Tendsto (fun n => (m n:ℝ)/N n) u (𝓝 δ) ∧
      Width.Reading C N j (fun n => slide (m n • step k) (X n)) s
        (M.op (δ • plane (tangent k)) x) := by
  obtain ⟨z,rfl,hz⟩ := hx
  obtain ⟨m,hm,hW⟩ := h k hk δ hδ
  obtain ⟨w,hw,hv⟩ := hW z
  refine ⟨m,hm,w,hw,fun q hq => ?_⟩
  have hl := (hz _ hq).add hv
  rw [add_zero] at hl
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hl
  filter_upwards [hb] with n hn
  have hd : (m n • step k) 2 = 0 := by simp [Stress.Fixed.Construction.Displacement.step_other hk]
  rw [borel_shift hn _ hd]
  refine (dist_triangle _ (row (m n • step k) (C.lift n z)) _).trans_eq ?_
  rw [(row _).isometry.dist_eq]

end Generic

open Equator.Loop.Time.Light.Plane (count)

theorem offset_wall {k : Fin 3} (hk : k ≠ 2) {δ : ℝ} (hδ : 0 < δ) (t : ℕ → ℝ) (n : ℕ) :
    wall (offset t (δ • tangent k) n) = (2 * count t δ n) • step k := by
  have h₀ : 0 ≤ δ * Real.exp (t n) / 2 := by positivity
  have hc : ⌊δ * Real.exp (t n) / 2⌋ = (count t δ n : ℤ) := by
    change _ = (⌊Real.exp (t n)/2 * δ⌋₊ : ℤ)
    rw [show Real.exp (t n)/2 * δ = δ * Real.exp (t n)/2 by ring,Int.natCast_floor_eq_floor h₀]
  funext i
  fin_cases k
  all_goals
    first
    | exact (hk rfl).elim
    | fin_cases i <;> simp [wall,offset,halfSteps,tangent,step,h₀,hc,two_mul]

variable {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t U atTop)
local notation "J" => toWhole hν hW ht
local notation "Θ" => Reality.plane hν (nested_le U hW) ht
local notation "H" => Hilbert hν (nested_le U hW) ht

include ht in
theorem real_motion (d : ℕ → Sweep.Site) (x : Ultra.Space U (family ν)) :
    Reality.limitAct (wholes ν) U (motion hν U d x) =
      motion hν U d (Reality.limitAct (wholes ν) U x) := by
  rw [← chosen_spec ht x,motion_vector,Reality.limit_vector,Reality.limit_vector,motion_vector]
  apply congrArg (Ultra.vector U)
  apply Subtype.ext
  funext n
  exact real_transport hν (d n) _

variable {P : Fiber} {j : P.E → Hilbert hν (nested_le U hW) ht}
    (hj : Realizes (Reality.plane hν (nested_le U hW) ht) P j)

theorem frame_rows (y : ℂ) (z : P.E) :
    ∃ w, j w = (translation hν hW ht).op (plane y) (j z) ∧
      Tendsto (fun n => dist (row (wall (offset t y n)) ((frame hν hW ht hj).lift n z))
        ((frame hν hW ht hj).lift n w)) U (𝓝 0) := by
  rw [translation_plane]
  have hv : (Θ).act (Planar.Recovery.Plane.Cone.Physical.shift hν hW ht y (j z)) =
      Planar.Recovery.Plane.Cone.Physical.shift hν hW ht y (j z) := by
    apply (J).injective
    rw [toWhole_real,embed_shift,displacement,real_motion hν ht,← toWhole_real,hj.fixed]
  obtain ⟨w,hw⟩ := hj.onto _ hv
  refine ⟨w,hw,?_⟩
  let ξ := chosen ht (J (j z))
  have hu : J (j w) = Ultra.vector U (ride hν (offset t y) ξ) := by
    unfold ξ
    rw [hw,embed_shift,displacement,← motion_vector,chosen_spec]
  refine (reading_close hν ht hu).congr fun n => ?_
  rw [Planar.Recovery.Plane.Cone.Position.ride_apply,carry_shift]
  rfl

theorem physical {N : ℕ → ℕ} (hN : Tendsto (fun n => (N n:ℝ)/Real.exp (t n)) U (𝓝 1)) :
    Sliding (frame hν hW ht hj) N j (translation hν hW ht) := by
  intro k hk δ hδ
  refine ⟨fun n => 2 * count t δ n,Axis.Purity.Plate.count_ratio hN hδ ht,fun z => ?_⟩
  have he : δ • plane (tangent k) = plane (δ • tangent k) := by ext <;> simp [plane]
  rw [he]
  simpa only [offset_wall hk hδ] using frame_rows hν hW ht hj (δ • tangent k) z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Shift
end
