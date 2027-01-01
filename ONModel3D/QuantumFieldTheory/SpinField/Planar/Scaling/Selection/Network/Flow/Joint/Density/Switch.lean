module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Term

/-! Pointwise simplifications of a weight change. On the disabled
part no estimate of the source weight is needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

variable {κ P : Type} [MeasurableSpace P] {F : Frame κ} {o : F.Tables} {r : ℕ}
    (W : Family → ℝ) {E : F.Quantity o P} {c : Weight P} {m : P → ℝ} {p : P}

theorem disabled {hm : Measurable m} (hp : m p = 0) :
    (F.scale E c m hm).form W p = 0 := by
  change Weight.trim E.weight c m F.bound p * E.form W p = _
  rw [Weight.trim,hp,ite_self,zero_mul]

theorem preserve {hm : Measurable m} (he : E.weight = c) (h : 1 ≤ F.bound)
    (hp : m p = 1) : (F.scale E c m hm).form W p = E.form W p := by
  rw [paid,hp,one_mul]
  rw [Weight.Pays,he,hp,abs_one,one_mul,sub_self,max_self,Real.exp_zero,mul_one]
  exact le_mul_of_one_le_left (c.pos p).le h

omit [MeasurableSpace P] in
theorem opened_weight {E₀ : F.Quantity o (Frame.Place r)}
    (h : E₀.weight = F.placed r) (K : F.Quantity o (Fin F.ends.count × Fin F.ends.count))
    (hk : K.weight = Weight.one) (n : ℕ) : (F.opened E₀ K hk n).weight = F.placed r := by
  cases n with
  | zero => exact h
  | succ n => rw [Frame.opened]; rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
