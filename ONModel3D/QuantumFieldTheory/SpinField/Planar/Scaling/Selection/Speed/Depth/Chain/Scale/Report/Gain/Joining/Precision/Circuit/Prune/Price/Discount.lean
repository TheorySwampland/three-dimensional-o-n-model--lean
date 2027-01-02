module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Price.Leg
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single discount pays for every separated collection of normalized field legs, including the empty one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset Filter MeasureTheory Real Reference Network
open Critical.Interaction (radius)
open Chain.Scale.Report.Gain.Joining
open Shield.Raw.Gate (discount)
open Precision.Forest (Pack)
open Recovery.Letter
open Meet.Marker (word)
open scoped Classical ENNReal

variable {A : Type} [Fintype A] {V : Reader (A × Tag.Bits)}
    {μ : FieldLaw 2} {δ t D K d : ℝ} {I : Type} {p : I → Spot}
    {U : Set Volume.Space} {Y : Field 2 → ℝ} {R : Spot → Prop}

theorem legs_eq [Fintype I] (μ : FieldLaw 2) (V : Reader (A × Tag.Bits)) (δ t K : ℝ)
    (p : I → Spot) :
    word univ (fun i => (p i).leg μ V δ t K) =
      (fun ω => |word univ (fun i => (p i).read μ V δ t 0) ω| *
        exp ((Fintype.card I:ℝ) * (-K/2))) := by
  funext ω
  simp only [word,Spot.leg,prod_mul_distrib,prod_const,card_univ,abs_prod,exp_natCast_mul]

theorem Squares.discount [Fintype I] (h : Squares μ V δ t D K) (hp : Wide p)
    (hd : D * bill p ≤ d) :
    MemLp (word univ (fun i => (p i).leg μ V δ t K)) 2 (Shield.Raw.Gate.discount μ.toMeasure d) ∧
    (∫ ω, (word univ (fun i => (p i).leg μ V δ t K) ω)^2 ∂Shield.Raw.Gate.discount μ.toMeasure d) ≤ 1 := by
  obtain ⟨hm,he⟩ := h p hp
  rw [legs_eq]
  refine ⟨?_,?_⟩
  · simp only [← Real.norm_eq_abs]
    exact (hm.norm.mul_const _).smul_measure ENNReal.ofReal_ne_top
  simp only [mul_pow,sq_abs]
  rw [Shield.Raw.Gate.discount,integral_smul_measure,ENNReal.toReal_ofReal (exp_pos _).le,
    smul_eq_mul,integral_mul_const]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (sq_nonneg _))
    (exp_pos _).le).trans ?_
  rw [← exp_natCast_mul,← exp_add,← exp_add,exp_le_one_iff]
  push_cast
  linarith only [hd]

theorem Squares.second (h : Squares μ V δ t D K)
    (hd : ∀ {I : Type} [Fintype I] (p : I → Spot), Wide p → (∀ i, R (p i)) → D * bill p ≤ d) :
    Precision.Forest.Second (Shield.Raw.Gate.discount μ.toMeasure d) (Leg R μ V δ t K) := by
  intro U Y hY
  obtain ⟨I,hI,p,hp,hr,_,rfl⟩ := pack_legs hY
  exact h.discount hp (hd p hp hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
