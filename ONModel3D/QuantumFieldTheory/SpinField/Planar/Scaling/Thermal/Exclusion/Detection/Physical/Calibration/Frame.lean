module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ratio.Frame
import Mathlib.Tactic.Module

/-! Real representatives in the Hilbert space of the original plane
compute the distances prescribed by the physical disk frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Stiffness.Markov (reindex)
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane (Whole Hilbert nested_le toWhole family)
open Equator.Plane.Bridge (Config)
open Equator.Rigid.Special.Axis.Purity
open Equator.Rigid.Special.Axis.Dilation.Reality
open Selection.Network.Eliminate.Origin.Outside (turn)
open Selection.Threshold (Fiber)
open Positive.Cross (Frame)
open Positive.Cross.Plane (State)
open scoped Topology ComplexConjugate

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)

theorem upright_row (x : Whole ν) :
    upright hν (row hν x) = (1/2 : ℂ) • (x + (whole ν).act x) := by
  apply Subtype.ext
  apply Lp.ext
  let s := ((whole ν).act x).val
  have hs : ⇑s =ᵐ[ν.toMeasure] fun σ => conj (x.val σ) := square_ae ν.toMeasure x.val
  change ⇑(upright hν (row hν x)).val =ᵐ[ν.toMeasure] ⇑((1/2 : ℂ) • (x.val + s))
  filter_upwards [upright_ae hν (row hν x),(forward_preserving hν).quasiMeasurePreserving.ae
    (carry_ae hν x),Lp.coeFn_smul (1/2 : ℂ) (x.val + s),Lp.coeFn_add x.val s,hs]
    with σ h₁ h₂ h₃ h₄ h₅
  have he : reindex (turn 0).symm (reindex (turn 0) σ) = σ := by
    funext y
    change σ (turn 0 ((turn 0).symm y)) = σ y
    rw [Equiv.apply_symm_apply]
  rw [h₁,row_embed,h₂,he,h₃,Pi.smul_apply,h₄,Pi.add_apply,h₅,Complex.add_conj,smul_eq_mul]
  push_cast
  ring

variable {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "H" => Hilbert hν (nested_le U hW) ht
local notation "Θ" => plane hν (nested_le U hW) ht

/-- The chosen row section made real at each mesh. -/
def realRows (x : H) : Ultra.sections (family ν) :=
  let s := chosen ht (toWhole hν hW ht x)
  (1/2 : ℂ) • (s + rows (wholes ν) s)

theorem realRows_apply (x : H) (i : ℕ) :
    (realRows hν hW ht x).val i =
      upright hν (row hν ((chosen ht (toWhole hν hW ht x)).val i)) :=
  (upright_row hν _).symm

theorem realRows_vector {x : H} (hx : (Θ).act x = x) :
    Ultra.vector U (realRows hν hW ht x) = toWhole hν hW ht x := by
  unfold realRows
  dsimp only
  rw [map_smul,map_add,← limit_vector,chosen_spec,← toWhole_real,hx]
  module

variable {P : Fiber}

/-- The complex coordinates of a real disk frame. The map may
already include the change of scale from the unit disk. -/
structure Coordinates (F : Frame P (U : Filter ℕ)) (j : P.E → H) : Prop where
  fixed : ∀ x, (Θ).act (j x) = j x
  lift : ∀ i x, F.lift i x = Equator.Rigid.Special.Axis.Purity.reading hν ht i (toWhole hν hW ht (j x))

variable {hν hW ht} {v : ℕ → State} {x : P.E}
variable {j : P.E → Hilbert hν (nested_le U hW) ht} {F : Frame P (U : Filter ℕ)}

theorem Coordinates.distance (c : Coordinates (P := P) hν hW ht F j) (x : P.E) (i : ℕ) (w : State) :
    dist (upright hν w) ((realRows hν hW ht (j x)).val i) =
      dist (Positive.Cross.Plane.embed w) (F.lift i x) := by
  rw [realRows_apply,LinearIsometry.dist_map,← Positive.Cross.Plane.embed.dist_map,
    row_embed,c.lift]
  rfl

theorem Coordinates.realizes (c : Coordinates (P := P) hν hW ht F j)
    {s : Ultra.sections (family ν)} (hs : ∀ i, upright hν (v i) = s.val i) :
    Positive.Disk.Cone.Realizes F v x ↔ Ultra.vector U s = toWhole hν hW ht (j x) := by
  rw [← realRows_vector hν hW ht (c.fixed x),← sub_eq_zero,← map_sub,← norm_eq_zero]
  have hn := Ultra.norm_vector U (s - realRows hν hW ht (j x))
  have hd (i) : ‖(s - realRows hν hW ht (j x)).val i‖ =
      dist (Positive.Cross.Plane.embed (v i)) (F.lift i x) := by
    rw [← c.distance,hs,dist_eq_norm]
    rfl
  simp only [hd] at hn
  refine ⟨fun h => tendsto_nhds_unique hn h,fun h => ?_⟩
  rw [h] at hn
  exact hn

theorem Coordinates.vacuum (c : Coordinates (P := P) hν hW ht F j)
    (hx : j x = Plane.origin hν (nested_le U hW) ht) :
    Positive.Disk.Cone.Realizes F (fun _ => Positive.Disk.origin) x :=
  (c.realizes (upright_origin hν)).mpr (by rw [hx,Plane.toWhole_origin])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration
end
