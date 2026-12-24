module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold.Prism

/-! The ring of diagonal layers `x 0 + x 1 = k` of the prism,
continuity/fold-spectrum.md, sections 1 and 3. A step joins two layers by the
bonds of the first two directions and carries half of the bonds inside each
layer. Reversing a step exchanges the two directions and keeps the table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold

open MeasureTheory LeeYang PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+} {n M : ℕ} [NeZero n] [NeZero M] (β : ℝ) (i j : Fin N)

/-- The bonds of the third direction inside a diagonal layer. -/
def rung (x : ZMod n × ZMod M → Spin N) : ℝ :=
  ∑ b, β * ⟪(x b).val, (x (b.1, b.2 + 1)).val⟫_ℝ

/-- A step of the ring. The table sits on the bonds which shift the layer
coordinate by one. -/
def forward (α : ZMod n × ZMod M → ℝ) (x y : ZMod n × ZMod M → Spin N) : ℂ :=
  (((rung β x + rung β y) / 2 : ℝ) : ℂ) +
    ∑ b, (bond β i j (α b) (x b) (y (b.1 + 1, b.2)) + bond β i j 0 (x b) (y b))

/-- The step read in the opposite order. -/
def backward (α : ZMod n × ZMod M → ℝ) (x y : ZMod n × ZMod M → Spin N) : ℂ :=
  (((rung β x + rung β y) / 2 : ℝ) : ℂ) +
    ∑ b, (bond β i j (α b) (x (b.1 + 1, b.2)) (y b) + bond β i j 0 (x b) (y b))

theorem star_forward (α : ZMod n × ZMod M → ℝ) (x y : ZMod n × ZMod M → Spin N) :
    star (forward β i j α y x) = backward β i j α x y := by
  simp only [forward, backward, star_add, star_sum, star_bond_swap, Complex.star_def,
    Complex.conj_ofReal, add_comm (rung β y)]

theorem continuous_rung : Continuous (rung (N := N) (n := n) (M := M) β) :=
  continuous_finsetSum _ fun b _ => continuous_const.mul
    ((continuous_subtypeVal.comp (continuous_apply b)).inner (𝕜 := ℝ)
      (continuous_subtypeVal.comp (continuous_apply (b.1, b.2 + 1))))

theorem continuous_forward (α : ZMod n × ZMod M → ℝ) :
    Continuous (fun z : (ZMod n × ZMod M → Spin N) × (ZMod n × ZMod M → Spin N) =>
      forward β i j α z.1 z.2) := by
  have hb (r : ℝ) (b c : ZMod n × ZMod M) :
      Continuous (fun z : (ZMod n × ZMod M → Spin N) × (ZMod n × ZMod M → Spin N) =>
        bond β i j r (z.1 b) (z.2 c)) :=
    (continuous_bond β i j r).comp
      (f := fun z : (ZMod n × ZMod M → Spin N) × (ZMod n × ZMod M → Spin N) => (z.1 b, z.2 c))
      (((continuous_apply b).comp continuous_fst).prodMk ((continuous_apply c).comp continuous_snd))
  exact (Complex.continuous_ofReal.comp ((((continuous_rung β).comp continuous_fst).add
    ((continuous_rung β).comp continuous_snd)).div_const 2)).add
      (continuous_finsetSum _ fun b _ => (hb _ _ _).add (hb _ _ _))

/-- The half contributions of the layers add up around the ring. -/
theorem sum_half {M : ℕ} [NeZero M] (V : Fin M → ℝ) : (∑ k, (V k + V (k + 1)) / 2) = ∑ k, V k := by
  have h : (∑ k : Fin M, V (k + 1)) = ∑ k, V k :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin M)) V
  rw [← Finset.sum_div, Finset.sum_add_distrib, h]
  ring

/-- The diagonal layers of the prism. -/
def diagonalChart (hn : M ∣ n) : Fin M × (ZMod n × ZMod M) ≃ ZMod n × ZMod M × ZMod M where
  toFun x := (x.2.1, ZMod.finEquiv M x.1 - ZMod.castHom hn (ZMod M) x.2.1, x.2.2)
  invFun x := ((ZMod.finEquiv M).symm (x.2.1 + ZMod.castHom hn (ZMod M) x.1), (x.1, x.2.2))
  left_inv x := by simp
  right_inv x := by simp

/-- The table of the step which leaves the diagonal layer `k`. -/
def content (L L' : ℕ) (t : ℝ) (k : ℤ) (b : ZMod n × ZMod M) : ℝ :=
  square L' (b.2.val : ℤ) * (square L (k - b.1.val) * t)

omit [NeZero n] in
theorem square_eq_of_dvd {L : ℕ} {x y : ℤ} (h : ((2 * L : ℕ) : ℤ) ∣ x - y) :
    square L x = square L y := by
  obtain ⟨c, hc⟩ := h
  rw [show x = y + 2 * L * c by push_cast at hc; linarith only [hc], square_add]

theorem square_val {L : ℕ} (hL : 2 * L ∣ M) (z : ℤ) :
    square L ((z : ZMod M).val : ℤ) = square L z := by
  apply square_eq_of_dvd
  refine (Int.natCast_dvd_natCast.mpr hL).trans ?_
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val, sub_self]

theorem crossTable_chart (hn : M ∣ n) {L : ℕ} (hL : 2 * L ∣ M) (L' : ℕ) (t : ℝ) (k : Fin M)
    (b : ZMod n × ZMod M) :
    crossTable L L' t (diagonalChart hn (k, b), 0) = content L L' t (k : ℕ) b := by
  have h : ZMod.finEquiv M k - ZMod.castHom hn (ZMod M) b.1 =
      (((k : ℕ) - (b.1.val : ℤ) : ℤ) : ZMod M) := by
    push_cast
    rw [← val_finEquiv M k, ZMod.natCast_zmod_val, ZMod.castHom_apply, ZMod.natCast_val]
  simp only [crossTable, diagonalChart, Equiv.coe_fn_mk, ite_true, h, square_val hL, content]

/-- The prism with the crossed waves is a ring of forward steps. -/
theorem twisted_cross_eq_loop (hn : M ∣ n) {L : ℕ} (hL : 2 * L ∣ M) (L' : ℕ) (t : ℝ) :
    twisted β (prismMap n M) i j (crossTable L L' t) = loop (prior (ZMod n × ZMod M) N) M
      (fun k x y => Complex.exp (forward β i j (content L L' t (k : ℤ)) x y)) := by
  refine twisted_eq_loop (diagonalChart hn) β _ i j _ _ fun τ => ?_
  rw [exponent, ← (diagonalChart hn).sum_comp, Fintype.sum_prod_type]
  have hb (k : Fin M) (b : ZMod n × ZMod M) :
      (∑ d : Fin 3, bond β i j (crossTable L L' t (diagonalChart hn (k, b), d))
        (unroll (diagonalChart hn) τ (diagonalChart hn (k, b)))
        (unroll (diagonalChart hn) τ (diagonalChart hn (k, b) + prismMap n M (Pi.single d 1)))) =
      (bond β i j (content L L' t (k : ℕ) b) (τ k b) (τ (k + 1) (b.1 + 1, b.2)) +
        bond β i j 0 (τ k b) (τ (k + 1) b)) +
          ((β * ⟪(τ k b).val, (τ k (b.1, b.2 + 1)).val⟫_ℝ : ℝ) : ℂ) := by
    have h0 : diagonalChart hn (k, b) + prismMap n M (Pi.single 0 1) =
        diagonalChart hn (k + 1, (b.1 + 1, b.2)) := by
      simp only [diagonalChart, prismMap_zero, Equiv.coe_fn_mk, Prod.mk_add_mk, add_zero,
        map_add, map_one, add_sub_add_right_eq_sub]
    have h1 : diagonalChart hn (k, b) + prismMap n M (Pi.single 1 1) =
        diagonalChart hn (k + 1, b) := by
      simp only [diagonalChart, prismMap_one, finEquiv_add_one, Equiv.coe_fn_mk, Prod.mk_add_mk,
        add_zero]
      rw [sub_add_eq_add_sub]
    have h2 : diagonalChart hn (k, b) + prismMap n M (Pi.single 2 1) =
        diagonalChart hn (k, (b.1, b.2 + 1)) := by
      simp [diagonalChart, prismMap_two]
    have c1 : crossTable L L' t (diagonalChart hn (k, b), 1) = 0 := by simp [crossTable]
    have c2 : crossTable L L' t (diagonalChart hn (k, b), 2) = 0 := by simp [crossTable]
    rw [Fin.sum_univ_three, h0, h1, h2, c1, c2, crossTable_chart hn hL, bond_zero β i j (N := N)
      (s := unroll (diagonalChart hn) τ (diagonalChart hn (k, b)))
      (t := unroll (diagonalChart hn) τ (diagonalChart hn (k, (b.1, b.2 + 1))))]
    simp only [unroll, Equiv.symm_apply_apply]
  simp only [hb, forward, Finset.sum_add_distrib (s := (Finset.univ : Finset (Fin M))),
    Finset.sum_add_distrib]
  rw [← Complex.ofReal_sum, sum_half (fun k => rung β (τ k))]
  simp only [rung, Complex.ofReal_sum]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold
