module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Density.Collar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Density.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Ratio
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Domination of two separated finite records. On the interior
side we cover the smaller record. On the exterior side we cover
the interface, leaving the other record unrestricted in size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Density

open MeasureTheory Finset StatisticalMechanics NonGaussian
open Stress.Fixed.Construction WallGate Angle
open Mesh.Root.Block (mem_move_box)
open scoped Classical

variable {V W Λ A : Finset Site} {h : ℝ} {r : ℕ} {c : Site}

private theorem small (hw : W ⊆ move c (box (4 * r))) {x : Site} (hx : x ∈ W) :
    ‖x - c‖ ≤ 4 * (r : ℝ) := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using (mem_move_box c x (4*r)).mp (hw hx)

private theorem bounded_seam (hw : W ⊆ move c (box (4 * r))) (hu : h ≤ 1)
    (hl : 15 ≤ h * (r : ℝ)) {x : Site} (hx : x ∈ Collar.seam W (h * r / 2) A) :
    ‖x - c‖ ≤ 5 * (r : ℝ) := by
  obtain ⟨w,hw',hclose⟩ := (mem_filter.mp hx).2.1
  have hr := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
  linarith only [hr,hl,hclose,small hw hw',norm_sub_le_norm_sub_add_norm_sub x w c]

private theorem scaled (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) (h : ℝ), 0 < h → h ≤ 1 → 15 ≤ h * (r : ℝ) →
      ∀ (c : Site) (D S T : Finset Site), (∀ x ∈ S, ‖x - c‖ ≤ 5 * (r : ℝ)) →
        (∀ x ∈ S, ∀ y ∈ T, h * r / 2 - 1 ≤ ‖y - x‖) →
          UniformCross D S T (C * (1/h)^3) := by
  obtain ⟨C,hC,hp⟩ := uniformCross_polynomial ht
  refine ⟨303^3 * C,by positivity,?_⟩
  intro r h hh hu hl c D S T hS hT
  have eq : 15 / h * (h * r / 3) = 5 * (r : ℝ) := by field_simp; ring
  apply UniformCross.mono (hp (15 / h) (by positivity) (h * r / 3) (by linarith only [hl])
    c D S T (by rw [eq]; exact hS) (fun x hx y hy =>
      le_trans (by linarith only [hl] : h * r / 3 ≤ h * r / 2 - 1) (hT x hx y hy)))
  have hg : (20 : ℝ) * (15 / h) + 3 ≤ 303 * (1 / h) := by
    field_simp
    linarith only [hu]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hg 3) hC.le).trans_eq ?_
  rw [mul_pow]
  ring

/-- A single inverse-cubic budget independent of the volume, exterior
configuration, translation, and shapes of the two records. -/
theorem finite_far (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) (c : Site) (V W Λ : Finset Site) (σ : SpinConfiguration 2)
      (h : ℝ), 0 < h → h ≤ 1 → 15 ≤ h * (r : ℝ) →
      W ⊆ move c (box (4*r)) → (∀ x ∈ W, ∀ y ∈ V, h * r ≤ ‖x - y‖) →
      neighborhood (V ∪ W) ⊆ Λ →
      Nonempty (Split (volumeLaw betaChi Λ 0 σ) V W (C * (1/h)^3)) := by
  obtain ⟨C,hC,hp⟩ := scaled ht
  refine ⟨4 * C,by positivity,?_⟩
  intro r c V W Λ σ h hh hu hl hw hv hi
  let s := h * r / 2
  have hgap : ∀ w ∈ W, ∀ v ∈ V, 2 * s ≤ ‖w - v‖ := by
    intro w hw' v hv'
    dsimp only [s]
    linarith only [hv w hw' v hv']
  have hf := Collar.family (by dsimp [s]; linarith only [hl] : 1 < s)
    ((subset_neighborhood _).trans hi) hgap
  rw [show 4 * C * (1 / h)^3 = 2 * (2 * (C * (1 / h)^3)) by ring]
  refine pair_split σ hi hf (by positivity) fun k => UniformCross.cost ?_ (hf.disjoint k)
  cases k
  · apply uniformCross_swap
    apply hp r h hh hu hl c
    · exact fun _ hx => bounded_seam hw hu hl hx
    intro x hx y hy
    rw [norm_sub_rev]
    exact Collar.away hgap false hy hx
  · apply hp r h hh hu hl c
    · intro x hx
      exact (small hw hx).trans (by linarith only [Nat.cast_nonneg (α := ℝ) r])
    exact fun _ hx _ hy => Collar.away hgap true hx hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Density
end
