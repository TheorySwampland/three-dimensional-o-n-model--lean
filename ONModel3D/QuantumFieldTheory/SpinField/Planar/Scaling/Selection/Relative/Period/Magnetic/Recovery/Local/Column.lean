module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Window


/-! Continuous insertion on a jet of local masses. Both the
empty and the occupied window use the same period and normalization. -/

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


namespace Window

variable (h : Window F q u k S a) (η : Wide) (hA : 1 ≤ F.protect) (hq : q < 1/2)
    (V : Values n (Mass F q)) (W : Fin k → Values n (Mass F q))

def column : Values n (Mass F u) :=
  multiply n (h.insert η hA hq) (Fin.cons V W)

def atPoint (y : S) : Values n (Mass F u) :=
  multiply n ((h.layout y).product η hA hq) (Fin.cons V W)

theorem average (i : Index n) : Average (region S) (h.column η hA hq V W i)
    (fun y => (a.val^3)⁻¹ • h.atPoint η hA hq V W y i) := by
  let g := fun y : S => (h.layout y).product η hA hq
  have hh (x : Fin (k+1) → Mass F q) :
      Average (region S) (h.insert η hA hq x)
        (fun y => (a.val^3)⁻¹ • g y x) := by
    exact (h.dominated η hA hq x).average.smul (a.val^3)⁻¹
  have hm := Average.multiply (f := fun y x => (a.val^3)⁻¹ • g y x) hh
    (Fin.cons V W) i
  simpa only [column,atPoint,multiply,Finset.smul_sum,smul_comm _ (a.val^3)⁻¹] using hm

theorem read_column (t : Values n (Table.Map (Flow.Slot.Local F u))) (P : Dual ℝ (Jet ℂ n))
    (f : Point 2 → ℝ)
    (he : ∀ y : S, (a.val^3)⁻¹ * P (read (h.atPoint η hA hq V W y) t) = f y.val) :
    IntegrableOn f S ∧ P (read (h.column η hA hq V W) t) = ∫ y in S, f y := by
  have hf : (fun y : S => P (read (fun i => (a.val^3)⁻¹ • h.atPoint η hA hq V W y i) t)) =
      (fun y => f y.val) := by
    ext y
    rw [← he]
    simp only [read_eq,map_smul,map_sum,_root_.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  have ht := Average.read (v := h.column η hA hq V W)
    (f := fun y i => (a.val^3)⁻¹ • h.atPoint η hA hq V W y i) (h.average η hA hq V W) t P
  rw [hf] at ht
  rw [integrableOn_iff_comap_subtypeVal h.measurable,← integral_subtype_comap h.measurable]
  exact ht

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local
end
