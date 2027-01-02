module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Guard.Pack
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Discount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Bound

/-! Charge one common volume factor. Each residual spends the square of the same allowance, also when the pack is empty. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset MeasureTheory
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Letter.Packet.Field.Annulus (band)
open Recovery.Strong.Magnetic (info info_le)
open Chain.Scale.Report.Gain.Joining
open Precision.Circuit.Prune
open Real
open scoped Classical

variable {t : ℝ}

open Network
open Precision.Forest (Pack)

variable {μ : FieldLaw 2} {ht : 100 ≤ t} {η ρ D d a : ℝ}
    {U : Set Volume.Space} {Y : Field 2 → ℝ} {R : Spot → Prop}

open Shield.Raw.Gate (discount)
open scoped ENNReal

theorem guard_payment {n : ℕ} {b : ℝ} (hρ : 0 ≤ ρ)
    (hsmall : exp D * ρ ≤ a^2) (hd : D*b ≤ D*(n:ℝ) + d) :
    exp (D*b) * ρ^n ≤ exp d * (a^n)^2 := by
  refine (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hd) (pow_nonneg hρ n)).trans ?_
  rw [add_comm,exp_add,mul_comm D,exp_natCast_mul,mul_assoc,← mul_pow,← pow_mul,
    mul_comm n, pow_mul]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg (exp_pos D).le hρ) hsmall n) (exp_pos d).le

theorem Guarded.second (hg : Guarded μ ht η ρ D) (hρ : 0 ≤ ρ) (ha : 0 < a)
    (hsmall : exp D * ρ ≤ a^2)
    (hd : ∀ {I : Type} [Fintype I] (p : I → Spot),
      (∀ i, R (p i)) → D * bill p ≤ D * Fintype.card I + d) :
    Precision.Forest.Second (discount μ.toMeasure d) (Guard R μ ht η a) := by
  intro U Y hY
  obtain ⟨I,hI,x,r,X,hp,_,hx,rfl⟩ := pack_guards hY
  let Z := fun ω => ∏ i, X i ω
  have hz (ω : Field 2) : Z ω ∈ Set.Icc (0:ℝ) 1 :=
    ⟨prod_nonneg fun i _ => ((hx i).2.2.1 ω).1,prod_le_one₀
      (fun i _ => ((hx i).2.2.1 ω).1) (fun i _ => ((hx i).2.2.1 ω).2)⟩
  have hc : Capped μ.toMeasure Z :=
    ⟨measurable_fun_prod _ fun i _ => (hx i).2.1.mono (info_le _) le_rfl,
      1,.of_forall fun ω => (abs_of_nonneg (hz ω).1).trans_le (hz ω).2⟩
  have he := hg x r X hp (fun i => (hx i).2.1) (fun i => (hx i).2.2.1)
    (fun i => (hx i).2.2.2)
  have h₂ : (∫ ω, (Z ω)^2 ∂μ.toMeasure) ≤ exp d * (a^Fintype.card I)^2 := by
    refine (integral_mono hc.square.integrable hc.integrable (fun ω => ?_)).trans
      (he.trans (guard_payment hρ hsmall (hd _ (fun i => (hx i).1))))
    change (Z ω)^2 ≤ Z ω
    rw [sq]
    exact mul_le_of_le_one_right (hz ω).1 (hz ω).2
  simp only [prod_div_distrib,prod_const,card_univ]
  refine ⟨?_,?_⟩
  · simp only [div_eq_mul_inv]
    exact (hc.mem.mul_const _).smul_measure ENNReal.ofReal_ne_top
  simp only [div_pow]
  rw [discount,integral_smul_measure,ENNReal.toReal_ofReal (exp_pos _).le,
    smul_eq_mul,integral_div,exp_neg,← div_eq_inv_mul,div_le_iff₀ (exp_pos d),one_mul,
    div_le_iff₀ (pow_pos (pow_pos ha _) 2)]
  exact h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
