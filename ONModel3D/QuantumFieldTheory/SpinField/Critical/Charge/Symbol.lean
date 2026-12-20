module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Rotor

/-! The four single-occurrence functions. Factoring each entry as a
column times a conjugate column exposes the two independent bit counts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

open scoped ComplexConjugate

def axis (z : Rotor) : ℝ := 1 - 2 * z.1.val

def complexSpin (z : Rotor) : ℂ :=
  2 * ((Real.sqrt z.1.val : ℂ) * z.2.val * (Real.sqrt (1-z.1.val) : ℂ))

def column (p : Prop) [Decidable p] (z : Rotor) : ℂ :=
  if p then (Real.sqrt z.1.val : ℂ) * z.2.val else (Real.sqrt (1-z.1.val) : ℂ)

def symbol (p q : Prop) [Decidable p] [Decidable q] (z : Rotor) : ℂ :=
  column p z * conj (column q z)

theorem continuous_axis : Continuous axis := by unfold axis; fun_prop

theorem continuous_complexSpin : Continuous complexSpin := by unfold complexSpin; fun_prop

theorem continuous_column (p : Prop) [Decidable p] : Continuous (column p) := by
  unfold column
  by_cases h : p <;> simp only [h,ite_true,ite_false] <;> fun_prop

theorem continuous_symbol (p q : Prop) [Decidable p] [Decidable q] :
    Continuous (symbol p q) :=
  (continuous_column p).mul (continuous_star.comp (continuous_column q))

@[simp] theorem symbol_ff (z : Rotor) : symbol False False z = (1 - z.1.val : ℝ) := by
  simp only [symbol,column,ite_false,Complex.conj_ofReal,← Complex.ofReal_mul,
    Real.mul_self_sqrt (sub_nonneg.mpr z.1.property.2)]

@[simp] theorem symbol_tt (z : Rotor) : symbol True True z = (z.1.val : ℂ) := by
  simp only [symbol,column,ite_true,map_mul,Complex.conj_ofReal]
  rw [mul_mul_mul_comm,Complex.mul_conj',Circle.norm_coe,← Complex.ofReal_mul,
    Real.mul_self_sqrt z.1.property.1]
  simp

@[simp] theorem symbol_tf (z : Rotor) : symbol True False z = complexSpin z / 2 := by
  simp only [symbol,column,ite_true,ite_false,Complex.conj_ofReal,complexSpin]
  ring

@[simp] theorem symbol_ft (z : Rotor) : symbol False True z = conj (complexSpin z) / 2 := by
  simp only [symbol,column,ite_true,ite_false,Complex.conj_ofReal,complexSpin,map_mul,map_ofNat]
  ring

def amplitude (n j : ℕ) (u : unitInterval) : ℝ :=
  (Real.sqrt u.val)^j * (Real.sqrt (1-u.val))^(n-j)

theorem amplitude_sq (n j : ℕ) (u : unitInterval) :
    amplitude n j u * amplitude n j u = u.val^j * (1-u.val)^(n-j) := by
  rw [amplitude,mul_mul_mul_comm,← mul_pow,← mul_pow,
    Real.mul_self_sqrt u.property.1,Real.mul_self_sqrt (sub_nonneg.mpr u.property.2)]

variable {α : Type}

theorem column_product (E : Finset α) (p : α → Prop) [DecidablePred p] (z : Rotor) :
    (∏ i ∈ E, column (p i) z) =
      (amplitude E.card (E.filter p).card z.1 : ℂ) * (z.2.val : ℂ)^(E.filter p).card := by
  have hc := Finset.card_filter_add_card_filter_not (s := E) p
  have hn : (E.filter (fun i => ¬p i)).card = E.card - (E.filter p).card := by omega
  simp only [column,Finset.prod_ite,Finset.prod_const,amplitude,hn,Complex.ofReal_mul,
    Complex.ofReal_pow,mul_pow]
  ring

theorem symbol_product (E : Finset α) (p q : α → Prop) [DecidablePred p] [DecidablePred q]
    (z : Rotor) :
    (∏ i ∈ E, symbol (p i) (q i) z) =
      ((amplitude E.card (E.filter p).card z.1 * amplitude E.card (E.filter q).card z.1 : ℝ) : ℂ) *
        ((z.2.val : ℂ)^(E.filter p).card * conj ((z.2.val : ℂ)^(E.filter q).card)) := by
  simp only [symbol,Finset.prod_mul_distrib,← map_prod,column_product,map_mul,
    Complex.conj_ofReal,Complex.ofReal_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
