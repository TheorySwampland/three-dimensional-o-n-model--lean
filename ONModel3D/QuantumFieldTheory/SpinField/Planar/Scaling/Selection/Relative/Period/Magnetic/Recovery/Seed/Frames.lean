module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Cylinder.Layout

/-! A finite subset of a lattice admits a local frame once all its cells fit. A covered point has a unique outer slot by strict containment of its center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q v s b : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a c : Spacing}

open UniqueCFT.Rigidity.Arc (Jet)
open Initial.Place (act compose)
open Mark.Tree (nodes)
open Recovery.Local (letter multiply)
open Flow.Slot (point)
open Finset

variable {η : Wide} {P : Probes n F u} {R : Family → Jet ℂ n}
    {m : Fin k → ℕ} {t : ℕ} {O : Family}



open Stress.Fixed.Construction.Mesh.Root (embed)

variable {D X : Finset Site} {d : ℝ}

structure OnGrid (X : Finset Site) (M : Layout F q u X.card) (d : ℝ) : Prop where
  center : ∀ i, M.center i = d • embed (X.equivFin.symm i).val
  scale : ∀ i, (M.scale i).val = d

def Contained (q u d : ℝ) (X : Finset Site) :=
  ∀ z ∈ X, ‖d • embed z‖ + d*q ≤ u

theorem grid_layout (F : Network.Flow.Frame κ) (hq : q < 1/2)
    (hd : 0 < d) (hm : d ≤ 1) (hp : ∃ p : ℤ, d = F.period^p)
    (h : Contained q u d X) : ∃ M : Layout F q u X.card, OnGrid X M d := by
  let M : Layout F q u X.card :=
    { center := fun i => d • embed (X.equivFin.symm i).val
      scale := fun _ => ⟨d,hd⟩
      small := fun _ => hm
      period := fun _ => hp
      inside := fun i => h _ (X.equivFin.symm i).property
      apart := fun i j hij => by
        have hne : (X.equivFin.symm i).val ≠ (X.equivFin.symm j).val :=
          fun e => hij (X.equivFin.symm.injective (Subtype.ext e))
        rw [← smul_sub,norm_smul_of_nonneg hd.le,← mul_add]
        exact mul_le_mul_of_nonneg_left ((show q+q ≤ 1 by linarith).trans
          (Cylinder.separated hne)) hd.le }
  exact ⟨M,fun _ => rfl,fun _ => rfl⟩

theorem OnGrid.contains {M : Layout F q u X.card} (h : OnGrid X M d) :
    Contained q u d X := by
  intro z hz
  have hi := M.inside (X.equivFin ⟨z,hz⟩)
  rw [h.center,h.scale,Equiv.symm_apply_apply] at hi
  exact hi

variable {A : Layout F v u k} {s₀ : Fin k → Site} {Y : Fin k → Finset Site}
    {B : ∀ i, Layout F q v (Y i).card} {c₀ : Fin k → ℝ}

structure Frames (A : Layout F v u k) (B : ∀ i, Layout F q v (Y i).card)
    (s₀ : Fin k → Site) (c₀ : Fin k → ℝ) (d : ℝ) : Prop where
  center : ∀ i, A.center i = d • embed (s₀ i)
  scale : ∀ i, (A.scale i).val * c₀ i = d
  subgrid : ∀ i, OnGrid (Y i) (B i) (c₀ i)

theorem Frames.offset (h : Frames (Y := Y) A B s₀ c₀ d) (i : Fin k) {z : Site}
    (hz : z ∈ Y i) :
    ‖d • embed (s₀ i + z) - A.center i‖ + d*q ≤ (A.scale i).val*v := by
  rw [h.center,map_add,smul_add,add_sub_cancel_left,← h.scale i,
    ← smul_smul,norm_smul_of_nonneg (A.scale i).property.le,mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left ((h.subgrid i).contains z hz) (A.scale i).property.le

theorem Frames.unique (h : Frames (Y := Y) A B s₀ c₀ d) (hd : 0 < d) (hq : 0 < q)
    {i j : Fin k} {z w : Site} (hz : z ∈ Y i) (hw : w ∈ Y j)
    (he : s₀ i + z = s₀ j + w) : i = j := by
  by_contra hij
  have hx := h.offset i hz
  have hy := h.offset j hw
  rw [he,norm_sub_rev] at hx
  linarith only [mul_pos hd hq,hx,hy,A.apart i j hij,
    norm_sub_le_norm_sub_add_norm_sub (A.center i) (d • embed (s₀ j + w)) (A.center j)]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
