module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Visible
public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Sign
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Sign

/-! Three components are separated from the exchange energy. The sum over the signs
of one of them turns its energy into a gas of loops -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator


open scoped ENNReal InnerProductSpace
open MeasureTheory PhaseDiagram LeeYang FixedCenter.Large FixedCenter.Large.Plane
open LayerBridge.Capacity (exchange)
open QuantumFieldTheory.SpinField.Critical.Charge

variable {I E : Type} [Fintype E] {N : ℕ+} {a b c : Fin N} {u v : E → I} {J : E → ℝ}

/-- The energy of one component. -/
def axisEnergy (c : Fin N) (u v : E → I) (J : E → ℝ) (σ : I → Spin N) : ℝ :=
  ∑ e, J e * ((σ (u e)).val c * (σ (v e)).val c)

/-- The energy of all components except three. -/
def rest (a b c : Fin N) (u v : E → I) (J : E → ℝ) (σ : I → Spin N) : ℝ :=
  exchange u v J σ - (axisEnergy a u v J σ + axisEnergy b u v J σ + axisEnergy c u v J σ)

theorem continuous_axis (i : I) (k : Fin N) : Continuous fun σ : I → Spin N => (σ i).val k :=
  (EuclideanSpace.proj k).continuous.comp (continuous_subtypeVal.comp (continuous_apply i))

theorem continuous_axisEnergy (c : Fin N) (u v : E → I) (J : E → ℝ) :
    Continuous (axisEnergy c u v J) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul
    ((continuous_axis _ _).mul (continuous_axis _ _))

theorem continuous_rest : Continuous (rest a b c u v J) :=
  (continuous_exchange u v J).sub (((continuous_axisEnergy a u v J).add
    (continuous_axisEnergy b u v J)).add (continuous_axisEnergy c u v J))

theorem exchange_visible (hab : a ≠ b) (σ : I → Spin N) : exchange u v J σ =
    visibleExchange a b u v J σ + axisEnergy a u v J σ + axisEnergy b u v J σ := by
  simp only [exchange, visibleExchange, axisEnergy, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [inner_split hab]
  simp only [coord, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  simp
  ring

theorem visibleExchange_eq (hab : a ≠ b) (σ : I → Spin N) :
    visibleExchange a b u v J σ = rest a b c u v J σ + axisEnergy c u v J σ := by
  rw [rest, exchange_visible hab]
  ring

theorem rest_eq_sum (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (σ : I → Spin N) :
    rest a b c u v J σ = ∑ e, J e * ∑ k ∈ ((Finset.univ.erase a).erase b).erase c,
      (σ (u e)).val k * (σ (v e)).val k := by
  simp only [rest, exchange, axisEnergy, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  let f (k : Fin N) := (σ (u e)).val k * (σ (v e)).val k
  have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)
  have h2 := Finset.add_sum_erase (Finset.univ.erase a) f
    (Finset.mem_erase.mpr ⟨hab.symm,Finset.mem_univ b⟩)
  have h3 := Finset.add_sum_erase ((Finset.univ.erase a).erase b) f
    (Finset.mem_erase.mpr ⟨hbc.symm,Finset.mem_erase.mpr ⟨hac.symm,Finset.mem_univ c⟩⟩)
  rw [FixedCenter.Large.Charge.Pairing.inner_eq_sum]
  change J e * (∑ k, f k) - _ = _
  rw [← h1, ← h2, ← h3]
  ring

theorem rest_congr (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {σ τ : I → Spin N}
    (h : ∀ i k, k ≠ a → k ≠ b → k ≠ c → (σ i).val k = (τ i).val k) :
    rest a b c u v J σ = rest a b c u v J τ := by
  rw [rest_eq_sum hab hac hbc, rest_eq_sum hab hac hbc]
  refine Finset.sum_congr rfl fun e _ => congrArg _ (Finset.sum_congr rfl fun k hk => ?_)
  obtain ⟨h3,h4⟩ := Finset.mem_erase.mp hk
  obtain ⟨h2,h5⟩ := Finset.mem_erase.mp h4
  have h1 := (Finset.mem_erase.mp h5).1
  rw [h _ k h1 h2 h3, h _ k h1 h2 h3]

theorem axisEnergy_congr {σ τ : I → Spin N} (h : ∀ i, (σ i).val c = (τ i).val c) :
    axisEnergy c u v J σ = axisEnergy c u v J τ := by simp only [axisEnergy, h]

/-- One component at every site and zero at the additional site. -/
def component (c : Fin N) (σ : I → Spin N) (o : Option I) : ℝ := o.elim 0 fun i => (σ i).val c

theorem abs_component_le (c : Fin N) (σ : I → Spin N) (o : Option I) : |component c σ o| ≤ 1 := by
  cases o with
  | none => simp [component]
  | some i =>
    have h := PiLp.norm_apply_le (σ i).val c
    rwa [norm_eq_of_mem_sphere, Real.norm_eq_abs] at h

variable [Fintype I] [DecidableEq I]

/-- The gas of loops of one component. -/
def axisPart (c : Fin N) (u v : E → I) (A : E ⊕ I → ℝ) (σ : I → Spin N) : ℝ≥0∞ :=
  soup (loopVisits (source (head u) (tail v)))
    (fun l => 2⁻¹ * loopWeight (source (head u) (tail v)) (target (head u) (tail v))
      (share fun k => ENNReal.ofReal (A k)) l) (axial (component c σ)) 0

omit [DecidableEq I] in
theorem lintegral_flip (ε : I → ℤˣ) {F : (I → Spin N) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ σ, F (FixedCenter.Large.Sign.flip c ε σ) ∂prior I N = ∫⁻ σ, F σ ∂prior I N := by
  have hm : MeasurePreserving (fun (σ : I → Spin N) i =>
      rotateSpin (FixedCenter.Large.Sign.isometry c (ε i)) (σ i)) (prior I N) (prior I N) :=
    measurePreserving_pi (fun _ : I => sphereLaw N) (fun _ => sphereLaw N)
      (f := fun i => rotateSpin (FixedCenter.Large.Sign.isometry c (ε i)))
        (fun _ => rotateSpin_measurePreserving _)
  have hf (σ : I → Spin N) : FixedCenter.Large.Sign.flip c ε σ = fun i =>
      rotateSpin (FixedCenter.Large.Sign.isometry c (ε i)) (σ i) :=
    funext fun i => FixedCenter.Large.Sign.flip_eq ε σ i
  simp only [hf]
  exact hm.lintegral_comp hF

/-- The energy of one component against a reading blind to its signs. -/
theorem lintegral_axis {A : E ⊕ I → ℝ} (hA : ∀ k, 0 ≤ A k) (hJ : ∀ e, A (.inl e) = J e)
    {F : (I → Spin N) → ℝ≥0∞} (hF : Measurable F)
    (hb : ∀ ε σ, F (FixedCenter.Large.Sign.flip c ε σ) = F σ) :
    ∫⁻ σ, F σ * ENNReal.ofReal (Real.exp (axisEnergy c u v J σ)) ∂prior I N =
      ∫⁻ σ, F σ * axisPart c u v A σ ∂prior I N := by
  let n : ℝ := (Fintype.card (I → ℤˣ) : ℝ)⁻¹
  have hn : 0 ≤ n := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hc := (continuous_axisEnergy (N := N) c u v J).rexp
  have hm (ε : I → ℤˣ) : Measurable fun σ : I → Spin N =>
      F σ * ENNReal.ofReal (Real.exp (axisEnergy c u v J (FixedCenter.Large.Sign.flip c ε σ))) :=
    hF.mul (hc.comp (FixedCenter.Large.Sign.continuous_flip ε)).measurable.ennreal_ofReal
  have h1 (ε : I → ℤˣ) : ∫⁻ σ, F σ * ENNReal.ofReal
      (Real.exp (axisEnergy c u v J (FixedCenter.Large.Sign.flip c ε σ))) ∂prior I N =
        ∫⁻ σ, F σ * ENNReal.ofReal (Real.exp (axisEnergy c u v J σ)) ∂prior I N := by
    have h := lintegral_flip (c := c) ε
      (F := fun σ => F σ * ENNReal.ofReal (Real.exp (axisEnergy c u v J σ)))
        (hF.mul hc.measurable.ennreal_ofReal)
    simpa only [hb] using h
  have h2 (σ : I → Spin N) : axisPart c u v A σ = ENNReal.ofReal n * ∑ ε : I → ℤˣ,
      ENNReal.ofReal (Real.exp (axisEnergy c u v J (FixedCenter.Large.Sign.flip c ε σ))) := by
    rw [axisPart, ← sign_loops u v hA rfl (abs_component_le c σ), ENNReal.ofReal_mul hn,
      ENNReal.ofReal_sum_of_nonneg fun ε _ => (Real.exp_pos _).le]
    refine congrArg (ENNReal.ofReal n * ·) (Finset.sum_congr rfl fun ε _ => ?_)
    refine congrArg (fun x => ENNReal.ofReal (Real.exp x)) ?_
    rw [Fintype.sum_sum_type, axisEnergy]
    simp only [head, tail, signed, component, Sum.elim_inl, Sum.elim_inr, Option.elim, mul_zero,
      Finset.sum_const_zero, add_zero, hJ, FixedCenter.Large.Sign.flip_hidden]
  have h3 : ENNReal.ofReal n * (Fintype.card (I → ℤˣ) : ℝ≥0∞) = 1 := by
    rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos), ENNReal.ofReal_natCast]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)
  simp only [h2, mul_left_comm (F _), Finset.mul_sum]
  rw [lintegral_finsetSum _ fun ε _ => (hm ε).const_mul _]
  simp only [lintegral_const_mul _ (hm _), h1]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, mul_comm _ (ENNReal.ofReal n),
    h3, one_mul]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator
end
