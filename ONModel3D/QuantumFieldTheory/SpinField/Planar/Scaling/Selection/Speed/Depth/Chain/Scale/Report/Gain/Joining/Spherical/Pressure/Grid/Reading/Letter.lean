module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Draw.Transition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Algebra.Scale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The ordinary and registered letters of a physical layer use different
units. Both are interpreted in the same algebra at the terminal cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading

open Finset Atlas Pressure.Geometry
open Acceleration.Scalar (Hull embed)
open scoped Classical
open Reference Translation.Vacuum Network.Flow
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Carrier
open Pressure.Convolution (lift)
open Seed.Cap.Occupied

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A} {κ E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Frame κ} {M : Model F}
    {k : ℕ} {p D r : ℝ}

set_option maxHeartbeats 540000
set_option synthInstance.maxHeartbeats 120000
theorem step_pos (hn : 0 < n) : 0 < 1/(n:ℝ) := by positivity

def unscale (M : Model F) (r : ℝ) (hn : 0 < n) (b : ℕ) (p : ℝ) (k : ℕ)
    (i : Finset (Cell n)) : Spherical.Projection.Carrier.Common E →ₗ[ℝ] Convolution.Space M r :=
  (Spherical.Projection.Price.weight b p (4*k) i.card)⁻¹ •
    (lift M (step_pos hn) r).comp total.toLinearMap

def letter (M : Model F) (r : ℝ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hn : 0 < n) (hb : 0 < b) (p D : ℝ) (k : ℕ) :
    Letters n (Spherical.Projection.Carrier.Common E) → Convolution.Space M r
  | .inl ⟨i,z⟩ => unscale M r hn b p k i (Acceleration.Scalar.real _ z)
  | .inr ⟨_,z⟩ => (extra b p D)⁻¹ •
      lift M (show 0 < (b:ℝ)/n by positivity) r (total (Acceleration.Scalar.real _ z))

def record (M : Model F) (r : ℝ) (ha : 0 ≤ A) (hn : 0 < n) (hb : 0 < b)
    (p D : ℝ) (k : ℕ) (α : Body n ha (Spherical.Projection.Carrier.Common E) →L[ℝ] Body n ha (Spherical.Projection.Carrier.Common E))
    (φ : Convolution.Space M r →ₗ[ℝ] ℝ) : Record n ha (Spherical.Projection.Carrier.Common E) where
  width := hn
  sign := α
  read s := (φ (s.map (letter M r E hn hb p D k)).prod : ℂ)

theorem first (M : Model F) (r : ℝ) (x : Record n ha (Spherical.Projection.Carrier.Common E))
    (hb : 0 < b) (p D : ℝ) (k : ℕ) (v : Body n ha (Spherical.Projection.Carrier.Common E))
    {i : Finset (Cell n)} (hi : i ∈ active n A ha) :
    Interpret.first x.board (letter M r E x.width hb p D k) v i =
      unscale M r x.width b p k i (Record.coordinate i v) := by
  change letter M r E x.width hb p D k (x.board.atom v i) = _
  rw [x.input i hi v]
  exact congrArg (unscale M r x.width b p k i) (Acceleration.Scalar.real_embed _)

private theorem lift_congr (M : Model F) (r : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : s = t) : lift M hs r = lift M ht r := by
  subst s
  rfl

private theorem parent_price (M : Model F) (r : ℝ) (hn : 0 < n) (hb : 0 < b)
    (z : Spherical.Projection.Carrier.Common E) :
    lift M (show 0 < (b:ℝ)/((n*b:ℕ):ℝ) by positivity) r (total z) =
      lift M (step_pos hn) r (total z) := by
  have he : (b:ℝ)/((n*b:ℕ):ℝ) = 1/n := by rw [Nat.cast_mul]; field_simp
  rw [lift_congr M r (by positivity : 0 < (b:ℝ)/((n*b:ℕ):ℝ)) (step_pos hn) he]

theorem registered (M : Model F) (r : ℝ) (x : Record (n*b) ha (Spherical.Projection.Carrier.Common E))
    (hn : 0 < n) (hb : 0 < b) (p D : ℝ) (k : ℕ) (hD : 1 ≤ D)
    (f : Cluster (n*b) → Spherical.Projection.Carrier.Common E) (j : Cluster (n*b)) :
    Interpret.label x.board (letter M r E x.width hb p D k)
      (fun j => embed _ (extra b p D • f j)) j = lift M (step_pos hn) r (total (f j)) := by
  have hd := extra_pos (by exact_mod_cast hb : (1:ℝ) ≤ b) p hD
  have he : letter M r E x.width hb p D k (.inr ⟨j,embed _ (extra b p D • f j)⟩) =
      lift M (step_pos hn) r (total (f j)) := by
    rw [letter,Acceleration.Scalar.real_embed,parent_price M r hn hb,map_smul,map_smul,
      inv_smul_smul₀ hd.ne']
  unfold Interpret.label
  split
  next hz =>
    refine Eq.trans ?_ he
    change embed _ (extra b p D • f j) = 0 at hz
    rw [hz,letter,map_zero,map_zero,map_zero,smul_zero]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading
end
