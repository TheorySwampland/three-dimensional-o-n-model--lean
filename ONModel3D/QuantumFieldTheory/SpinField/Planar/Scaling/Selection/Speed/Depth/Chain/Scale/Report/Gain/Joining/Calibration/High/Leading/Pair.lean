module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Couple
import Mathlib.Tactic.FinCases

/-! Read the detector and the two period legs directly from the
unit two-point function of the moving law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading

open Critical Network Network.Flow
open Critical.Interaction (Kernel UnitTwoPoint)
open Mark (Space Agrees moment view phi Interior)
open Mobius.Table (monic)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {K : Kernel 2} {δ : ℝ} {L : Space ℝ →ₗ[ℝ] ℝ}
    (hL : Agrees L K δ) (hs : Mobius.Table.Symmetric K) (hp : UnitTwoPoint K δ)

include hL

theorem value_word {w : Family} (hw : Mark.Interior w) :
    moment L w = Mobius.Table.value K (Mark.encode δ (Mark.word ℝ w)) :=
  hL _ (Submodule.subset_span ⟨w,hw,rfl⟩)

include hs hp

theorem pair (a b : Spacing) :
    moment L (Frame.couple a b) = a.val^δ * b.val^δ := by
  have hi : Mark.Interior (Frame.couple a b) := by
    refine ⟨Frame.couple_plain a b,?_⟩
    change Function.Injective (fun i : Fin 2 => ((Frame.couple a b).2 i).center)
    have hn : (0 : Point 2) ≠ Pi.single 0 1 := by
      intro e
      have he := congrFun e 0
      simp at he
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hn h).elim
    · exact (hn h.symm).elim
    · rfl
  rw [value_word hL hi,Mark.encode_word]
  refine Eq.trans ?_ (Frame.couple_value hs hp a b)
  unfold allLegs
  simp only [ite_eq_left (Frame.couple_plain a b _)]

theorem two {z : Point 2} (hz : z ≠ 0) (i j : Fin 2) :
    view L (leaf ((z,Frame.unit.2),i)) (phi ℝ j) =
      if i = j then QFTInfra.Foundation.radius z ^ (-2*δ) else 0 := by
  let w := join (leaf ((z,Frame.unit.2),i)) (leaf (Frame.unit,j))
  have hw : Mark.Interior w := by
    constructor
    · change ∀ l : Fin 2, (w.2 l).marks = 0
      intro l
      fin_cases l <;> rfl
    change Function.Injective (fun l : Fin 2 => (w.2 l).center)
    intro k l h
    fin_cases k <;> fin_cases l
    · rfl
    · exact (hz h).elim
    · exact (hz h.symm).elim
    · rfl
  have he : Mark.encode δ (Mark.word ℝ w) = monic ![i,j] ![z,0] := by
    rw [Mark.encode_word]
    change (∏ l : Fin 2, fieldAt δ (w.2 l).pin) = _
    rw [Fin.prod_univ_two,monic,Fin.prod_univ_two]
    change ((1:ℝ)^δ • MvPolynomial.X (i,z)) * ((1:ℝ)^δ • MvPolynomial.X (j,(0:Point 2))) = _
    rw [Real.one_rpow,one_smul,one_smul]
    rfl
  have hi : Function.Injective (![z,0] : Fin 2 → Point 2) := by
    intro k l h
    fin_cases k <;> fin_cases l
    · rfl
    · exact (hz h).elim
    · exact (hz h.symm).elim
    · rfl
  rw [phi,Mark.view_word]
  change moment L w = _
  rw [value_word hL hw,he,Mobius.Table.value_monic hs _ hi]
  erw [hp i j z 0 hz,sub_zero,Stress.Geometry.interaction_radius]
  rfl

theorem diagonal {κ : Type} (F : Frame κ) (k : ℕ) (i j : Fin 2) :
    (F.ratio.val^δ)^(2*k) * view L (Slot.Room.far F k i) (phi ℝ j) =
      if i = j then 1 else 0 := by
  have hb := F.ratio.property
  have hn : (Pi.single 0 (F.ratio.val^k) : Point 2) ≠ 0 := by
    intro e
    have h := Mark.Book.axis F k
    rw [e,Mobius.Table.radius_zero] at h
    exact (pow_pos hb k).ne h
  rw [Slot.Room.far,two hL hs hp hn,Mark.Book.axis]
  split
  · rw [← Real.rpow_mul_natCast hb.le,← Real.rpow_natCast_mul hb.le,← Real.rpow_add hb]
    rw [show δ * ((2*k:ℕ):ℝ) + (k:ℝ) * (-2*δ) = 0 by push_cast; ring,Real.rpow_zero]
  rw [mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading
end
