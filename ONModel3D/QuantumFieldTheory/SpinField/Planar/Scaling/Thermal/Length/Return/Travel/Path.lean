module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Travel.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Path
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Travel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Travel.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius

/-! A packet displacement on a moving sequence of lattices. The
distance between the two packets fixes a physical radius, whereas
the number of layers left for reflection grows with the mesh index. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Critical Filter NonGaussian QFTInfra.Foundation
open Collision (UnitFn)
open Collision.Split (sites)
open Collision.Split.Travel (along_path near gap cost)
open FirstZero.Return (Tail)
open FirstZero.Orbit (mesh_tendsto)
open Harmonic.Magnetic (mesh)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

def Travel (ν : Path) (z : UnitFn) (U : Tail) : Prop :=
  ∀ (k : ℕ) (x y : Point 2), x ≠ y → ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ᶠ j in (U.val : Filter ℕ),
      let a := mesh j
      ∀ (u v : Fin k → Site),
      (∀ i, dist (latticePoint a.val (u i)) x ≤ δ) →
      (∀ i, dist (latticePoint a.val (v i)) y ≤ δ) →
      ∀ w : Site, ‖latticePoint a.val w‖ ≤ δ →
        |sites (ν j) (z a).val (fun i => w + u i) v - sites (ν j) (z a).val u v| ≤
          C * ‖latticePoint a.val w‖

variable {ν : Path} {z : UnitFn} {U : Tail}

theorem travel_on (h : SeparatedBound ν z U) : Travel ν z U := by
  intro k x y hxy
  let δ := dist x y / 66
  have hδ : 0 < δ := div_pos (dist_pos.mpr hxy) (by norm_num)
  obtain ⟨M,hM,he⟩ := h.apart δ hδ
  let D := (k.factorial:ℝ) * M^k
  have hD : 0 < D := mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos hM _)
  refine ⟨δ,10 * D / δ,hδ,by positivity,?_⟩
  filter_upwards [he,(mesh_tendsto U).eventually (eventually_le_atBot (⟨δ,hδ⟩ : Spacing))]
    with j hC' ha
  let a := mesh j
  change a.val ≤ δ at ha
  let b := ⌈δ / a.val⌉₊
  have hb : δ ≤ a.val * (b:ℝ) := (div_le_iff₀' a.property).mp (Nat.le_ceil _)
  have hb' : a.val * (b:ℝ) ≤ 2 * δ := by
    have ht : (b:ℝ) < δ / a.val + 1 := Nat.ceil_lt_add_one (div_pos hδ a.property).le
    rw [← sub_lt_iff_lt_add,lt_div_iff₀' a.property] at ht
    linarith only [ha,ht]
  have hsub (w : Site) (hw : (b:ℝ) ≤ ‖w‖) : (z a).val ^ 2 * twoPoint (ν j) w ≤ M := by
    apply hC' w
    exact hb.trans (mul_le_mul_of_nonneg_left (hw.trans (le_add_of_nonneg_right zero_le_one))
      a.property.le)
  intro _ u v hu hv w hw
  rw [norm_sample_site] at hw
  refine (along_path (F := sites (ν j) (z a).val) (by positivity : 0 ≤ 2 * (D / ((b:ℝ)+1)))
    (Travel.swap (h.free j) _) (fun n d _ _ => Travel.step (h.free j) (z a).property.le hM.le hsub n d)
    (gap ha hb' (x := x) (y := y) (by unfold δ; linarith))
    (fun i => near ha hb (hu i)) (fun i => near ha hb (hv i))
    (le_of_mul_le_mul_left (hw.trans hb) a.property)).trans (cost hD.le hδ hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
