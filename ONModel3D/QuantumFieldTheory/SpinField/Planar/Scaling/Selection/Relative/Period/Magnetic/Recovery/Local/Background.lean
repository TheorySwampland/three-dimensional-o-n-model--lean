module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Margin


/-! Common physical window and common local column for the empty
cell and the response outside all child cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local

open MeasureTheory Network Network.Flow Module
open UniqueCFT.Rigidity.Arc (Jet)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Topology Classical

variable {κ A : Type} {F : Network.Flow.Frame κ} {u q v s : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a : Spacing}


variable (h : Margin F q v u s a) (η : Wide) (hA : 1 ≤ F.protect) (hq : q < 1/2)
    (V : Values n (Mass F q))

def letter (U : Values n (A → Mass F q)) (c : A) : Values n (Mass F q) := fun i => U i c

namespace Margin

def total : Values n (Mass F u) :=
  h.blank.window.column η hA hq V Fin.elim0

def source (y : cube v) : Values n (Mass F u) :=
  h.blank.window.atPoint η hA hq V Fin.elim0 y

theorem read_total (t : Values n (Table.Map (Flow.Slot.Local F u))) (P : Dual ℝ (Jet ℂ n))
    (f : Point 2 → ℝ)
    (he : ∀ y : cube v, (a.val^3)⁻¹ * P (read (h.source η hA hq V y) t) = f y.val) :
    IntegrableOn f (cube v) ∧ P (read (h.total η hA hq V) t) = ∫ y in cube v, f y :=
  h.blank.window.read_column η hA hq V Fin.elim0 t P f he

variable [Fintype A] (U : Values n (A → Mass F q)) (L : Layout F u u k)
    (hs : ∀ i, s ≤ (L.scale i).val) (p : A → (Fin k → A) → ℝ)

def forcing : Values n (A → Mass F u) :=
  fun i c => ∑ x, p c x • (h.window L hs).window.column η hA hq V (fun j => letter U (x j)) i

def update (y : core v L) : Values n (A → Mass F u) :=
  fun i c => ∑ x, p c x • (h.window L hs).window.atPoint η hA hq V (fun j => letter U (x j)) y i

theorem average (c : A) (i : Index n) :
    Average (region (core v L)) (h.forcing η hA hq V U L hs p i c)
      (fun y => (a.val^3)⁻¹ • h.update η hA hq V U L hs p y i c) := by
  simp only [forcing,update,Finset.smul_sum,smul_comm (a.val^3)⁻¹ (p c _)]
  exact Average.sum _ fun x _ =>
    ((h.window L hs).window.average η hA hq V (fun j => letter U (x j)) i).smul (p c x)

theorem read_outer (c : A) (t : Values n (Table.Map (Flow.Slot.Local F u)))
    (P : Dual ℝ (Jet ℂ n)) (f : Point 2 → ℝ)
    (he : ∀ y : core v L, (a.val^3)⁻¹ *
      P (read (letter (h.update η hA hq V U L hs p y) c) t) = f y.val) :
    IntegrableOn f (core v L) ∧
      P (read (letter (h.forcing η hA hq V U L hs p) c) t) = ∫ y in core v L, f y := by
  have hf : (fun y : core v L => P (read (fun i =>
      (a.val^3)⁻¹ • h.update η hA hq V U L hs p y i c) t)) = (fun y => f y.val) := by
    ext y
    rw [← he]
    simp only [letter,read_eq,map_smul,map_sum,_root_.smul_apply,smul_eq_mul,
      Finset.mul_sum,mul_assoc]
  have ht := Average.read (v := letter (h.forcing η hA hq V U L hs p) c)
    (f := fun y i => (a.val^3)⁻¹ • h.update η hA hq V U L hs p y i c)
    (h.average η hA hq V U L hs p c) t P
  rw [hf] at ht
  rw [integrableOn_iff_comap_subtypeVal (core_measurable _ _),
    ← integral_subtype_comap (core_measurable _ _)]
  exact ht

end Margin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local
end
