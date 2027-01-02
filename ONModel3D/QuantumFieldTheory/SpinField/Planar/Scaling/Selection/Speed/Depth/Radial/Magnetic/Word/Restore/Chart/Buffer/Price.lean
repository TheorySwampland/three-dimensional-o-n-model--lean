module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Chart.Slot
import Mathlib.Tactic.Linarith

/-! A single annulus costs the same for every placement in the real chart. Neither global separation of the centers nor a bound on the chosen depth is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Chart.Buffer

open Finset Filter Critical
open QFTInfra.Foundation (Point)
open Chain.Scale.Report.Gain.Joining
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Shield.Cascade
open Shield.Frontier.Letter.Physical
open Shield.Zoom (Cluster)
open Shield.Lattice (Regular)
open Experiment (Layout)
open Ancestor (names)
open scoped Classical
attribute [local instance 2000] indexDecidable stopDecidable

variable {I : Type} {p : I → Spot} {d : I → ℕ} {m n i₀ : ℕ} {H t : ℝ}

variable [Fintype I] {C : Chart m n H t p d} {L : Layout m} {A : Finset L.Index}
    {ht : 100 ≤ t}
    (a : Placement.Layout A (spacing m n i₀) (label p d) (sizeAt p d ht) (C.level i₀) C.u C.z)

theorem point (hH : 100 ≤ H) {i : Position d} {x : L.Index} (hx : x ∈ a.only i) :
    L.level x = C.level i₀ i + 1 ∧
    dist (coordinate (spacing m n i₀) L x) (label p d i) ≤ 10*reach p d t i := by
  obtain ⟨w,_,rfl⟩ := mem_image.mp hx
  have h : C.Present i₀ L := fun v => a.present v.1 v.2
  change L.level (a.slot ⟨i,w⟩).val = _ ∧
    dist (coordinate _ L (a.slot ⟨i,w⟩).val) _ ≤ _
  rw [a.placed]
  refine ⟨rfl,?_⟩
  rw [dist_eq_norm]
  exact (Collision.norm_le_radius _).trans (center_band h hH ht ⟨i,w⟩).1.le

theorem count (i : Position d) : (a.only i).card ≤ capacity m H := by
  unfold Placement.Layout.only
  refine card_image_le.trans ?_
  rw [card_univ,Fintype.card_coe]
  exact C.shell_size i

theorem grouped (hH : 100 ≤ H) (i : Position d) {N : ℕ}
    (hN : 20*(H*width m) ≤ (width m:ℝ)^N) :
    Cluster L 0 0 (a.only i) (C.level i₀ i+1+N) := by
  refine cluster (spacing m n i₀)
    (fun _ hx => (point a hH hx).1.le.trans (Nat.le_add_right ..)) ?_
  intro x hx y hy
  have he : scale (spacing m n i₀) m (C.level i₀ i+1+N) =
      C.a (C.depth i) * (width m:ℝ)^N := by
    rw [scale,pow_add,← mul_assoc,← C.active_scale i₀ i]
    rfl
  rw [he]
  have h₁ := (point a hH hx).2
  have h₂ := (point a hH hy).2
  rw [dist_comm (coordinate (spacing m n i₀) L y)] at h₂
  linarith only [h₁,h₂,dist_triangle (coordinate (spacing m n i₀) L x)
    (label p d i) (coordinate (spacing m n i₀) L y),C.upper i,
    mul_le_mul_of_nonneg_left hN (C.positive (C.depth i)).le]

theorem price (hm : 0 < m) (H : ℝ) :
    ∃ K ≥ (1:ℝ), ∀ {I : Type} [Fintype I] {p : I → Spot} {d : I → ℕ} {n : ℕ}
      {t : ℝ} {C : Chart m n H t p d} {i₀ : ℕ} {L : Layout m} {A : Finset L.Index}
      (_ : 100 ≤ H) {ht : 100 ≤ t}
      (a : Placement.Layout A (spacing m n i₀) (label p d) (sizeAt p d ht) (C.level i₀) C.u C.z)
      (i : Position d), ∃ l ≥ 1, Cluster L 0 0 (a.only i) l ∧ ((names L 0 l (a.only i)).card:ℝ) ≤ K := by
  have hr : 1 < (width m:ℝ) := by exact_mod_cast (show 1 < width m by unfold width; omega)
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (20*(H*width m)) hr
  refine ⟨((capacity m H * (N+1) + 1:ℕ):ℝ),Nat.one_le_cast.mpr (Nat.succ_pos _),?_⟩
  intro I _ p d n t C i₀ L A hH ht a i
  refine ⟨C.level i₀ i+1+N,by omega,grouped a hH i hN.le,Nat.cast_le.mpr ?_⟩
  exact (names_size (N := N) (b := C.level i₀ i + 1) (fun _ hx => (point a hH hx).1)).trans
    ((Nat.mul_le_mul_right _ (count a i)).trans (Nat.le_succ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Chart.Buffer
end
