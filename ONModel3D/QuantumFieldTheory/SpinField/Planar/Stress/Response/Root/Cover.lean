module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Ordinary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Initial

/-! A deterministic finite grid contains every active cell and its
hundred-width neighborhood, for almost every public phase. Its
radius in mesh units grows like the reciprocal physical spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology
open Mesh.Root (Nets)
open Scaling


variable {N : Nets} {b : Bool} {w : Nets.Sample} {a i : Site}
    {n : ℕ} {h M L D : ℝ} {u : Test}

def phaseIn (b : Bool) (w : Nets.Sample) : Prop := (Nets.side w b).1.1 ∈ Mesh.Root.cell

theorem phaseIn_ae (b : Bool) : ∀ᵐ w ∂Nets.law.toMeasure, phaseIn b w := by
  have hp : MeasurePreserving (fun p : Height.Ordered => p.1.1) Height.orderedLaw.toMeasure
      Mesh.Root.offsetLaw.toMeasure := measurePreserving_fst.comp measurePreserving_fst
  have hs := hp.comp (Nets.preserving_side b)
  have hc : ∀ᵐ y ∂Mesh.Root.offsetLaw.toMeasure, y ∈ Mesh.Root.cell :=
    ae_restrict_mem Mesh.Root.measurableSet_cell
  exact hs.quasiMeasurePreserving.ae hc

theorem phaseIn.zero (hw : phaseIn b w) (N : Nets) :
    ‖N.point w (b,0)‖ ≤ N.length b := by
  let p := (Nets.side w b).1.1
  have hp : ‖p‖ ≤ 1 := by
    have ht := Mesh.Root.norm_offset_le p
    rw [Mesh.Root.offset, Set.indicator_of_mem hw] at ht
    exact ht
  have hℓ := N.length_pos b
  have hk : 0 < (N.k:ℝ) := by exact_mod_cast N.k_pos
  change ‖(N.length b / N.k) • Grid.turn w.1 (p + Mesh.Root.embed 0)‖ ≤ _
  rw [map_zero, add_zero, norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_eq_mul_div, div_le_iff₀ hk]
  exact mul_le_mul_of_nonneg_left ((Grid.turn_le _ p).trans (by linarith [N.hk])) hℓ.le

theorem radial_position (N : Nets) (b : Bool) (w : Nets.Sample)
    (hL : 1 ≤ L) (i : Site) :
    i ∈ Grid.Net.cells N.k L ↔
      radius (N.point w (b,i) - N.point w (b,0)) ≤ N.length b * (100*L) := by
  have he : N.point w (b,i) - N.point w (b,0) =
      N.length b • Grid.turn w.1 (Grid.Net.relative N.k i) := by
    have hh := N.point_localTag w (b,0) i
    change N.point w (b,0+i) - N.point w (b,0) = N.length b • _ at hh
    rwa [zero_add] at hh
  rw [he, Geometry.radius_smul (N.length_pos b).le, mul_le_mul_iff_right₀ (N.length_pos b)]
  exact Grid.Net.radial (by linarith [N.hk]) hL i w.1

def Covers (N : Nets) (b : Bool) (w : Nets.Sample) (R : Local.Region u)
    (n : ℕ) (M L : ℝ) : Prop :=
  ∀ a ∈ R.roots (mesh n), ∀ i ∈ N.single w a b,
    ∀ j : Grid.Net.Index N.k M, i + j.val ∈ Grid.Net.cells N.k L

theorem covers (R : Local.Region u)
    (hw : phaseIn b w) (hℓ : N.length b = n*h)
    (hn : 0 < n) (hh : 0 < h) (hM : 1 ≤ M) (hm : h*M ≤ 1)
    (hD : 0 < D) (hR : ∀ p ∈ R.carrier, ‖p‖ ≤ D) :
    Covers N b w R n M ((D+4)/h) := by
  intro a ha i hi j
  have hs : h ≤ 1 := (le_mul_of_one_le_right hh.le hM).trans hm
  have hL : 1 ≤ (D+4)/h := (one_le_div hh).mpr (by linarith)
  have hp : ‖Grid.embed a‖ ≤ n*D := by
    have ht := hR (position (mesh n) a) ((R.mem_roots _ a).mp ha)
    change ‖(mesh n).val • Grid.embed a‖ ≤ D at ht
    rwa [norm_smul, Real.norm_of_nonneg (mesh n).property.le, mesh_val hn,
      inv_mul_le_iff₀ (by positivity)] at ht
  have he : ‖N.point w (b,i+j.val)‖ ≤ n*D + (1 + N.length b * (100*M)) := by
    let t := N.cellRecord b a (w,i)
    have hx : N.point w (b,i+j.val) =
        Grid.embed a + Grid.Net.center N.k (N.length b) t.1 t.2.1 j.val :=
      N.cellRecord_center b a w i hi j.val
    rw [hx]
    exact (norm_add_le _ _).trans (add_le_add hp
      (Grid.Net.center_bound (by linarith [N.hk]) (N.length_pos b).le hM _ _ j))
  apply (radial_position N b w hL _).mpr
  refine (Collision.Ring.radius_le_two_norm _).trans ?_
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add he (hw.zero N)))
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have eq : N.length b * (100 * ((D+4)/h)) = n * (100 * (D+4)) := by
    rw [hℓ]
    field_simp
  rw [eq, hℓ]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
