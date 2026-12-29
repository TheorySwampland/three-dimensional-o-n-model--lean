module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Slice.Equation

/-! Induction on the dual filtration identifies the gradients of
two normalized frames and their full stationary increments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Mark.Slice

open Module MvPowerSeries Reference.Action Reference.Action.Series Finset IsLocalRing

variable {ι B : Type} [Fintype ι] [DecidableEq ι] [CommRing B] [Algebra ℝ B]
    {E V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V]
    (φ : MvPowerSeries ι ℝ →ₐ[ℝ] B) {M : ℕ}
    (ht : maximalIdeal (MvPowerSeries ι ℝ)^(M+1) ≤ RingHom.ker φ.toRingHom)
    {T : Module.End (MvPowerSeries ι ℝ) (Series ι E)} {P : Module.End ℝ E}
    {δ : E →ₗ[ℝ] V} {J : ι → Dual ℝ E}
    {U : ι → E} {x w : ι → Series ι E} {b c : Matrix ι ι (MvPowerSeries ι ℝ)}

include ht in
theorem compare_dual
    (ht₀ : ∀ v, term 0 (T v) = P (term 0 v))
    (hk : ∀ _ : ι, ∀ z, δ z = 0 → ∀ d, δ (Shift.piece T d z) = 0)
    (hr : (∀ z, δ z = 0 → δ (P z) = 0) →
      ∀ (y : E) (u : ι → ℝ), (∀ i, J i y = 0) →
      δ (P y - y) = δ (∑ i, u i • U i) → δ y = 0 ∧ u = 0)
    (hw : ∀ j, term 0 (w j) = U j)
    (hx : ∀ i j, evaluate (J i) (x j) = 0)
    (hc : ∀ i j, constantCoeff (c i j) = 0)
    (he : ∀ j (g : Dual ℝ V), φ (evaluate (g.comp δ) (T (x j))) =
      φ (evaluate (g.comp δ) (x j + (∑ i, c i j • x i) + ∑ i, b i j • w i))) :
    ∀ n L, Order φ n L → ∀ j, δ (read φ M L (x j)) = 0 ∧ ∀ i, L (φ (b i j)) = 0 := by
  intro n
  induction n with
  | zero =>
    intro L hl j
    exact ⟨by rw [zero_vector φ ht hl,map_zero],fun i => order_zero φ hl _⟩
  | succ n ih =>
    intro L hl j
    have hs (z) (hz : δ z = 0) : δ (P z) = 0 := by
      have h : δ (term 0 (T (embed z))) = 0 := hk j z hz 0
      rwa [ht₀,initial] at h
    have hJ (i) : J i (read φ M L (x j)) = 0 := by rw [dual φ ht,hx,map_zero,map_zero]
    have hi (i) (f) (hf : constantCoeff f = 0) :
        δ (read φ M (move L (φ f)) (x i)) = 0 :=
      (ih _ (order_move φ hl hf) i).1
    have hb (i) (f) (hf : constantCoeff f = 0) :
        move L (φ f) (φ (b i j)) = 0 := (ih _ (order_move φ hl hf) j).2 i
    have h := equation φ ht ht₀ (hk j) (w := w) (b := fun i => b i j) (c := fun i => c i j)
      (hi j) hi hb (fun i => hc i j) (he j)
    simp only [hw] at h
    obtain ⟨hz,hu⟩ := hr hs _ (fun i => L (φ (b i j))) hJ h
    exact ⟨hz,fun i => congrFun hu i⟩

include ht in
theorem compare
    (ht₀ : ∀ v, term 0 (T v) = P (term 0 v))
    (hk : ∀ _ : ι, ∀ z, δ z = 0 → ∀ d, δ (Shift.piece T d z) = 0)
    (hr : (∀ z, δ z = 0 → δ (P z) = 0) →
      ∀ (y : E) (u : ι → ℝ), (∀ i, J i y = 0) →
      δ (P y - y) = δ (∑ i, u i • U i) → δ y = 0 ∧ u = 0)
    (hw : ∀ j, term 0 (w j) = U j)
    (hx : ∀ i j, evaluate (J i) (x j) = 0)
    (hc : ∀ i j, constantCoeff (c i j) = 0)
    (he : ∀ j (g : Dual ℝ V), φ (evaluate (g.comp δ) (T (x j))) =
      φ (evaluate (g.comp δ) (x j + (∑ i, c i j • x i) + ∑ i, b i j • w i))) :
    (∀ j (g : Dual ℝ V), φ (evaluate (g.comp δ) (x j)) = 0) ∧
    ∀ i j, φ (b i j) = 0 := by
  have hv (L : Dual ℝ B) := compare_dual φ ht ht₀ hk hr hw hx hc he _ L (order_top φ ht L)
  constructor
  · intro j g
    rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
    intro L
    rw [← dual φ ht,LinearMap.comp_apply,(hv L j).1,map_zero]
  · intro i j
    rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
    exact fun L => (hv L j).2 i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Mark.Slice
end
