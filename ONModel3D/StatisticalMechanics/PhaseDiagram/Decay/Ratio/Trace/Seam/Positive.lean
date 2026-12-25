module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam.Energy
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam.Side
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Positive
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Projection

/-! Neutral moments of sites are strictly positive on a connected side,
plateau/seamfield.md. At fixed outer coordinates the phases form a ferromagnetic XY
model, and the character of a neutral table is a product of characters along paths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam

open MeasureTheory Product
open StatisticalMechanics.LeeYang (mean prior partition)
open LayerBridge.Capacity (exchange continuous_exchange)
open QuantumFieldTheory.SpinField.Critical.Charge
open scoped ComplexConjugate InnerProductSpace

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {i j : Fin N}
  {u v : E → I} {J : E → ℝ} {b : I → ℝ} {ξ : I × Fin N → ℝ}

/-- Two sites are joined by a bond. -/
def Bonded (u v : E → I) (x y : I) : Prop := ∃ e, (u e = x ∧ v e = y) ∨ (u e = y ∧ v e = x)

/-- The characters of the bonds. -/
def bonds (u v : E → I) (e : E) : XY.Charge I := XY.evaluation (u e) / XY.evaluation (v e)

theorem fourier_bond (u v : E → I) {A : E → ℝ} (hA : ∀ e, 0 < A e) {x y : I}
    (h : Bonded u v x y) :
    0 < XY.fourier (bonds u v) A (XY.evaluation x / XY.evaluation y) := by
  classical
  have key (e : E) : 0 < XY.fourier (bonds u v) A (bonds u v e) := by
    by_cases he : u e = v e
    · rw [bonds, he, div_self', XY.fourier_one]
      exact one_pos
    · refine FixedCenter.Moderate.Sweep.fourier_pos _ (fun e => (hA e).le) (hA e)
        ⟨Function.update 1 (u e) (-1), ?_⟩
      change XY.re (Function.update (1 : I → Circle) (u e) (-1) (u e) /
        Function.update (1 : I → Circle) (u e) (-1) (v e)) ≠ 1
      rw [Function.update_self, Function.update_of_ne (Ne.symm he), Pi.one_apply, div_one]
      norm_num [XY.re]
  obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact key e
  · rw [← inv_div, XY.Current.fourier_inv]
    exact key e

theorem fourier_path (u v : E → I) {A : E → ℝ} (hA : ∀ e, 0 < A e) {x y : I}
    (h : Relation.ReflTransGen (Bonded u v) x y) :
    0 < XY.fourier (bonds u v) A (XY.evaluation x / XY.evaluation y) := by
  induction h with
  | refl => rw [div_self', XY.fourier_one]; exact one_pos
  | tail _ h ih =>
    have := FixedCenter.Moderate.Sweep.fourier_mul_pos _ (fun e => (hA e).le) ih
      (fourier_bond u v hA h)
    rwa [div_mul_div_cancel] at this

/-- The character of labels at sites. -/
def character (P : Multiset I) : XY.Charge I := (P.map XY.evaluation).prod

theorem fourier_neutral (u v : E → I) {A : E → ℝ} (hA : ∀ e, 0 < A e)
    (hc : ∀ x y, Relation.ReflTransGen (Bonded u v) x y) (P : Multiset I) :
    ∀ M : Multiset I, P.card = M.card →
      0 < XY.fourier (bonds u v) A (character P / character M) := by
  induction P using Multiset.induction_on with
  | empty =>
    intro M h
    obtain rfl := Multiset.card_eq_zero.mp h.symm
    rw [div_self', XY.fourier_one]
    exact one_pos
  | cons x P ih =>
    intro M h
    obtain ⟨y, hy⟩ := Multiset.card_pos_iff_exists_mem.mp
      (show 0 < M.card by rw [← h, Multiset.card_cons]; omega)
    obtain ⟨M, rfl⟩ := Multiset.exists_cons_of_mem hy
    have := FixedCenter.Moderate.Sweep.fourier_mul_pos _ (fun e => (hA e).le)
      (fourier_path u v hA (hc x y)) (ih M (by simpa using h))
    rw [div_mul_div_comm] at this
    simpa only [character, Multiset.map_cons, Multiset.prod_cons] using this

/-- The product of the radii at the labels. -/
def radii (w : I → Disc i j) (P : Multiset I) : ℝ := (P.map fun x => discRadius (w x)).prod

omit [Fintype I] in
theorem radii_pos {w : I → Disc i j} (hw : ∀ x, 0 < discRadius (w x)) (P : Multiset I) :
    0 < radii w P :=
  Multiset.prod_pos fun a ha => by
    obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp ha
    exact hw x

variable [DecidableEq I]

theorem labels_joined (hij : i ≠ j) (P M : Multiset I) (w : I → Disc i j) (z : I → Circle) :
    (labels i j (points P) (points M) (joined I hij (w, z))).re =
      radii w P * radii w M * XY.re ((character P / character M) z) := by
  have hv (x : I) : value i j (Pi.single x 1) (joined I hij (w, z)) =
      (discRadius (w x) : ℂ) * (z x : ℂ) := by
    rw [value, Finset.sum_eq_single_of_mem x (Finset.mem_univ x) fun y _ hy => by
      rw [Pi.single_eq_of_ne hy, Complex.ofReal_zero, zero_mul], Pi.single_eq_same,
      Complex.ofReal_one, one_mul]
    exact coord_joinSpin hij _ _
  have hp (P : Multiset I) : ((points P).map fun f => value i j f (joined I hij (w, z))).prod =
      (radii w P : ℂ) * (character P z : ℂ) := by
    induction P using Multiset.induction_on with
    | empty => simp [points, radii, character]
    | cons x P ih =>
      simp only [points, Multiset.map_cons, Multiset.prod_cons, hv] at ih ⊢
      rw [ih, radii, radii, character, character, Multiset.map_cons, Multiset.map_cons,
        Multiset.prod_cons, Multiset.prod_cons]
      change _ = _ * ((z x * (P.map XY.evaluation).prod z : Circle) : ℂ)
      push_cast
      ring
  have hm : ((points M).map fun f => conj (value i j f (joined I hij (w, z)))).prod =
      (radii w M : ℂ) * conj (character M z : ℂ) := by
    rw [← Complex.conj_ofReal (radii w M), ← map_mul, ← hp, map_multiset_prod, Multiset.map_map]
    rfl
  rw [labels, hp, hm, mul_mul_mul_comm, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  change _ = _ * XY.re (character P z / character M z)
  rw [XY.re, div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj]

/-- The part of the energy which depends on the outer coordinates only. -/
def frozen (i j : Fin N) (u v : E → I) (J : E → ℝ) (b : I → ℝ) (ξ : I × Fin N → ℝ)
    (w : I → Disc i j) : ℝ :=
  ∑ e, J e * ⟪(w (u e)).val, (w (v e)).val⟫_ℝ + ∑ x, ∑ l,
    if h : Outer i j l then field i j b ξ x l * (w x).val ⟨l, h.1, h.2⟩ -
      penalty i j b x l * (w x).val ⟨l, h.1, h.2⟩ ^ 2 else 0

omit [DecidableEq I] in
theorem energy_joined (hij : i ≠ j) (w : I → Disc i j) (z : I → Circle) :
    Real.exp (energy i j u v J b ξ (joined I hij (w, z))) = Real.exp (frozen i j u v J b ξ w) *
      XY.angleWeight (bonds u v) (fun e => J e * (discRadius (w (u e)) * discRadius (w (v e)))) 1
        z := by
  rw [XY.angleWeight, ← Real.exp_add, energy, frozen, exchange, tail]
  congr 1
  have h1 : ∑ x, ∑ l, (field i j b ξ x l * (joined I hij (w, z) x).val l -
      penalty i j b x l * (joined I hij (w, z) x).val l ^ 2) = ∑ x, ∑ l,
      if h : Outer i j l then field i j b ξ x l * (w x).val ⟨l, h.1, h.2⟩ -
        penalty i j b x l * (w x).val ⟨l, h.1, h.2⟩ ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun l _ => ?_
    split_ifs with hl
    · rw [joined, joinSpin_other hij _ _ l hl.1 hl.2]
    · simp only [field, penalty, ite_eq_right hl, zero_mul, sub_zero]
  rw [h1, add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  have hz : ((z (u e)).val * conj (z (v e)).val).re = XY.re (bonds u v e z) := by
    change _ = XY.re (z (u e) / z (v e))
    rw [XY.re, div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj]
  rw [joined, joined, inner_joinSpin, mul_add, Pi.one_apply, mul_one, mul_assoc, hz]
  dsimp only
  ring

/-- A neutral moment of sites is strictly positive on a connected side. -/
theorem moment_pos (hij : i ≠ j) (hJ : ∀ e, 0 < J e)
    (hc : ∀ x y, Relation.ReflTransGen (Bonded u v) x y) (b : I → ℝ) (ξ : I × Fin N → ℝ)
    {P M : Multiset I} (hn : P.card = M.card) :
    0 < moment i j (energy i j u v J b ξ) (points P) (points M) := by
  have hH := continuous_energy i j u v J b ξ
  refine div_pos ?_ (LeeYang.partition_pos hH)
  let F (σ : I → Spin N) : ℝ :=
    (labels i j (points P) (points M) σ).re * Real.exp (energy i j u v J b ξ σ)
  have hF : Continuous F :=
    (Complex.continuous_re.comp (continuous_labels i j _ _)).mul hH.rexp
  let A (w : I → Disc i j) (e : E) : ℝ := J e * (discRadius (w (u e)) * discRadius (w (v e)))
  have hz (w : I → Disc i j) : (∫ z, F (joined I hij (w, z)) ∂XY.product I) =
      radii w P * radii w M * Real.exp (frozen i j u v J b ξ w) *
        (XY.fourier (bonds u v) (A w) (character P / character M) *
          XY.partition (bonds u v) (A w) 1) := by
    rw [XY.fourier, div_mul_cancel₀ _ (XY.partition_pos _ _ _).ne', XY.coefficient,
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [F]
    rw [labels_joined, energy_joined]
    ring
  have hr : ∀ᵐ w ∂discProduct i j I, ∀ x, 0 < discRadius (w x) :=
    ae_all_iff.mpr fun x => (measurePreserving_eval (fun _ : I => discLaw i j) x).quasiMeasurePreserving.ae
      (ae_discRadius_pos i j)
  have hp : ∀ᵐ w ∂discProduct i j I, 0 < ∫ z, F (joined I hij (w, z)) ∂XY.product I := by
    filter_upwards [hr] with w hw
    rw [hz]
    exact mul_pos (mul_pos (mul_pos (radii_pos hw P) (radii_pos hw M)) (Real.exp_pos _))
      (mul_pos (fourier_neutral u v (fun e => mul_pos (hJ e) (mul_pos (hw _) (hw _))) hc P M hn)
        (XY.partition_pos _ _ _))
  have hi : Integrable (fun w => ∫ z, F (joined I hij (w, z)) ∂XY.product I) (discProduct i j I) :=
    ((hF.comp (continuous_joined I hij)).integrable_of_hasCompactSupport
      (μ := (discProduct i j I).prod (XY.product I)) (.of_compactSpace _)).integral_prod_left
  have ht := integral_joined I hij hF
  change 0 < ∫ σ, F σ ∂spinProduct N I
  rw [ht, integral_pos_iff_support_of_nonneg_ae (hp.mono fun w h => h.le) hi]
  have hs : Function.support (fun w => ∫ z, F (joined I hij (w, z)) ∂XY.product I) =ᵐ[discProduct i j I]
      Set.univ := by
    filter_upwards [hp] with w hw
    exact iff_of_true hw.ne' trivial
  rw [measure_congr hs]
  simp

/-- The energy of a connected side is a stable system. -/
theorem isSystem_energy (hij : i ≠ j) (hJ : ∀ e, 0 < J e)
    (hc : ∀ x y, Relation.ReflTransGen (Bonded u v) x y) (hb : ∀ x, 0 ≤ b x)
    (ξ : I × Fin N → ℝ) : IsSystem hij (energy i j u v J b ξ) where
  admits := admits_energy i j u v (fun e => (hJ e).le) hb ξ
  turned := turned_energy hij u v J b ξ
  positive _ _ hn := moment_pos hij hJ hc b ξ hn

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam
end
