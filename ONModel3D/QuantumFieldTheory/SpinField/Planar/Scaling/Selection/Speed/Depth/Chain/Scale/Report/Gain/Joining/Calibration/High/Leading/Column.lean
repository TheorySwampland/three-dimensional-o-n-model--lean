module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Ratio
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! Test a relation on four low columns against the vacuum and two
central spins. The coefficient of the odd word cannot vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading

open Network Network.Flow
open Mark (Space moment Dilates Interior Exterior)
open Letter.Period.Magnetic.Short (lens)
open Slot (shrinkBy)
open Critical (Spacing)
open scoped Classical

variable {L : Space ℝ →ₗ[ℝ] ℝ} {H : Family → ℝ} {B : Spacing} {γ h : ℝ}

def blank : Family := ⟨0,Fin.elim0⟩

def center (j : Fin 2) := leaf (Frame.unit,j)

def column (I : Family) : Fin 4 → Family := ![I,blank,center 0,center 1]

theorem exterior_blank : Mark.Exterior blank :=
  ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

theorem interior_center (j : Fin 2) : Mark.Interior (center j) :=
  ⟨fun _ => rfl,fun (i j : Fin 1) _ => Subsingleton.elim i j⟩

theorem interior_column {I : Family} (h : Mark.Interior I) (i : Fin 4) : Mark.Interior (column I i) := by
  fin_cases i
  · exact h
  · exact ⟨exterior_blank.1,exterior_blank.2.1⟩
  · exact interior_center 0
  exact interior_center 1

def read (H : Family → ℝ) (B : Spacing) (I O : Family) (n : ℕ) :=
  H (join O (shrinkBy (lens B n) I))

def Killed (H : Family → ℝ) (B : Spacing) (γ : ℝ) (I : Family) (c : Fin 4 → ℝ) :=
  ∀ O, Mark.Exterior O → Limited γ (fun n => ∑ i, c i * read H B (column I i) O n)

theorem killed {I : Family} {c : Fin 4 → ℝ} (hc : Killed H B γ I c)
    (hd : Dilates H B h) (O : Family) (hO : Mark.Exterior O) :
    Limited γ (fun n => c 0 * read H B I O n + c 1 * read H B blank O n +
      c 2 * (h^n * H (join O (center 0))) + c 3 * (h^n * H (join O (center 1)))) := by
  have he (i : Fin 2) (n : ℕ) : read H B (center i) O n = h^n * H (join O (center i)) :=
    hd.center n O hO i
  have hz := hc O hO
  simp only [Fin.sum_univ_four] at hz
  change Limited γ (fun n => c 0 * read H B I O n + c 1 * read H B blank O n +
    c 2 * read H B (center 0) O n + c 3 * read H B (center 1) O n) at hz
  simpa only [he] using hz

theorem blank_read (hd : Dilates (moment L) B h) (I : Family) (hi : Plain I) (n : ℕ) :
    read (moment L) B I blank n = moment L I := by
  unfold read
  refine Eq.trans ?_ (hd.common n I hi)
  rw [moment,moment,Mark.word_join]
  have he : Mark.word ℝ blank = 1 := Finset.prod_of_isEmpty (ι := Fin 0) _
  rw [he,one_mul]

theorem coefficient {I : Family} (hi : Mark.Interior I) (ho : Odd I.1)
    (hn : moment L blank = 1) (hb : Mark.Balanced L)
    (hd : Dilates (moment L) B h) (hγ : 1 < γ) {c : Fin 4 → ℝ}
    (hc : Killed (moment L) B γ I c) : c 1 = 0 := by
  apply Limited.constant hγ
  have he (j : Fin 2) : moment L (center j) = 0 :=
    hb _ (interior_center j).1 (show Odd 1 from odd_one)
  have hu (n : ℕ) : (∑ i, c i * read (moment L) B (column I i) blank n) = c 1 := by
    simp_rw [fun i => blank_read hd (column I i) (interior_column hi i).1 n]
    change (∑ i, c i * moment L (column I i)) = _
    simp [Fin.sum_univ_four,column,hb I hi.1 ho,hn,he]
  simpa only [hu] using hc blank exterior_blank

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading
end
