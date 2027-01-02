module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Include the input as one more separated test in the comparison with independent free cubes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Relative

open Finset MeasureTheory TreeJet TreeJet.Replace
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open Thermal.Dose.Prediction (Clear)
open QFTInfra.Lattice.MaximalCorrelation (translate)
open Meet.Marker (word mix rest)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {μ : ProbabilityMeasure Ω} {H : Observable} {m : ℕ} {C D η : ℝ}
    {I : Type} [Fintype I] {z : I → Site} {l : I → ℕ} {f g : I → Observable}

def CutPrice (C : ℝ) :=
  ∀ m : ℕ, 0 < m → WallGate.Cost betaChi (box (4*m)) (box m) (cubeWall (4*m)) C

theorem cut_price : ∃ C > (0:ℝ), CutPrice C := by
  obtain ⟨C,hC,ht⟩ := WallGate.heatedPinning Current.bounded_twist
  exact ⟨C,hC,fun m hm => (ht betaChi Threshold.betaChi_pos.le le_rfl m hm).1⟩

def ClearAt (z : I → Site) (l : I → ℕ) (m : ℕ) :=
  Clear (fun i : Option I => i.elim 0 z) (fun i => i.elim m l) univ

theorem product (hμ : IsFreeBoundaryState betaChi μ) (hC : 0 < C) (hc : CutPrice C)
    (hz : ClearAt z l m) (hf : Factors l f)
    (hh : IsBoundedObservable H) (hs : DependsOn H (box m : Set Site)) :
    |∫ σ, word univ (localize z f) σ * H σ ∂μ.toMeasure| ≤
      C*prediction H m * ∏ i, C*prediction (f i) (l i) := by
  let x := fun i : Option I => i.elim 0 z
  let r := fun i : Option I => i.elim m l
  let F := fun i : Option I => i.elim H f
  have h : Clear x r univ := hz
  have hb : ∀ i, IsBoundedObservable (F i) := by
    rintro (_ | i)
    · exact hh
    exact hf.bounded i
  have hd (i) : DependsOn (F i) (box (max 1 (r i)) : Set Site) := by
    rw [max_eq_right (show 1 ≤ r i from (h i (mem_univ _)).1)]
    cases i with
    | none => exact hs
    | some i => exact hf.supported i
  have hp := Thermal.Dose.Prediction.product (Y := fun i => C*prediction (F i) (r i))
    hμ hC (fun i hi => hc _ (h i hi).1) h hb hd
    (fun i => mul_nonneg hC.le (prediction_nonneg ..)) (fun _ _ => le_rfl)
    (fun i hi => False.elim (hi (mem_univ i)))
  simp only [Fintype.prod_option] at hp
  refine le_trans (le_of_eq ?_) hp
  apply congrArg abs
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change _ = H (QFTInfra.Lattice.MaximalCorrelation.translate 0 σ) * ∏ i, f i (QFTInfra.Lattice.MaximalCorrelation.translate (z i) σ)
  rw [show QFTInfra.Lattice.MaximalCorrelation.translate 0 σ = σ from funext (fun i => congrArg σ (zero_add i)),mul_comm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Relative
end
