module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Letter.Variance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Replacement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Group
import Mathlib.Tactic.Ring

/-! A private input in the actual odd lattice tiling. The
conditional means are translates of one fine rule. The variance
estimate uses the coin of each input exactly once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Draw

open MeasureTheory StatisticalMechanics
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Band.Tree (child combine width_combine grouped)
open Letter (Sensor Word)
local notation "Ω" => SpinConfiguration 2

structure Marker {A : Type} [Fintype A] {c : Site} {l : ℕ} (S : Sensor A c l)
    (H : Fin 2 → A → ℝ) (F : Fin 2 → Ω → ℝ) : Prop where
  bounded : ∀ j a, |H j a| ≤ 1
  translated : ∀ σ i j, (S.read σ i).mean (H j) = F j (shift (center c l i) σ)

def reading {A : Type} (m : ℕ) (H : Fin 2 → A → ℝ) (z : ℝ)
    (w : Site → ℝ) (j : Fin 2) (a : Word A m) :=
  sample (H j) (fun i : ↥(box m) => w i.val * z) a

theorem center_child (c : Site) (l m : ℕ) (i : Site) (d : ↥(box m)) :
    center c l (child m i d) = center (center c (combine m l) i) l d.val := by
  simp only [center,child,width_combine,mul_smul,smul_add,add_assoc]

variable {A : Type} [Fintype A] {c : Site} {l m : ℕ} {S : Sensor A c l}
    {H : Fin 2 → A → ℝ} {F : Fin 2 → Ω → ℝ}

theorem Marker.bound (h : Marker S H F) (j : Fin 2) (σ : Ω) : |F j σ| ≤ 1 := by
  have he : shift (center c l 0) (shift (-c) σ) = σ := by
    funext i
    simp [shift,center]
  have hh := (S.read (shift (-c) σ) 0).abs_mean_bound (h.bounded j)
  rwa [h.translated,he] at hh

theorem Marker.average (h : Marker S H F) (m : ℕ) (σ : Ω) (z : ℝ)
    (i : Site) (w : Site → ℝ) (j : Fin 2) :
    expected (fun d : ↥(box m) => S.read σ (child m i d)) (H j)
      (fun d => w d.val * z) =
      coarse (center c (combine m l) i) l m z F w j σ := by
  simp only [expected,h.translated,center_child,coarse,blend,place,mul_assoc]
  rw [Finset.sum_coe_sort (box m) (fun d =>
    w d * (z * F j (shift (center (center c (combine m l) i) l d) σ)))]

theorem Marker.variance (h : Marker S H F) (m : ℕ) (σ : Ω) (z : ℝ)
    (i : Site) (w : Site → ℝ) (j : Fin 2) (v : ℝ) :
    ((grouped S m).read σ i).mean (fun x => (reading m H z w j x - v)^2) ≤
      8 * (∑ d : ↥(box m), (w d.val * z)^2) +
      2 * (coarse (center c (combine m l) i) l m z F w j σ - v)^2 := by
  rw [← h.average]
  exact compare _ _ _ (h.bounded j) v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Draw
end
