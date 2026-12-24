module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Flux

/-! The squared conditional drift dominates the gradient form,
uniform-phase-diagram/center/sign.md, lines 80–110. A small failure of
concavity of the visible potentials is absorbed by the weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open Projection (Poly ev visible outside mem_outside ev_mul ev_X ev_add ev_sub ev_sum ev_C
  continuous_ev evC evC_apply visible_pderiv)

variable {I : Type} [Fintype I] {N : ℕ+} {a : Fin N} {V ψ : Poly I N}
  {A : I → I → ℝ} {c : I → ℝ} {κ : ℝ}

/-- The integral with a visible weight, as a linear functional. -/
def totalL (V : Poly I N) : C(I → Spin N, ℝ) →ₗ[ℝ] ℝ where
  toFun F := ∫ σ, F σ * Real.exp (ev V σ) ∂prior I N
  map_add' F G := by
    rw [← integral_add (Projection.integrable_weight V F.continuous)
      (Projection.integrable_weight V G.continuous)]
    exact integral_congr_ae (ae_of_all _ fun σ => add_mul _ _ _)
  map_smul' r F := by
    rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun σ => mul_assoc _ _ _)

theorem totalL_mono (V : Poly I N) {F G : C(I → Spin N, ℝ)} (h : ∀ σ, F σ ≤ G σ) :
    totalL V F ≤ totalL V G :=
  integral_mono (Projection.integrable_weight V F.continuous)
    (Projection.integrable_weight V G.continuous) fun σ =>
      mul_le_mul_of_nonneg_right (h σ) (Real.exp_pos _).le

/-- A function of the hidden coordinates as a reading. -/
def hiddenC (a : Fin N) (f : (I → ℝ) → ℝ) (hf : Continuous f) : C(I → Spin N, ℝ) :=
  ⟨fun σ => f (hidden a σ), hf.comp continuous_hidden⟩

theorem reading_eq (V p : Poly I N) {f : (I → ℝ) → ℝ} (hf : Continuous f) :
    reading a V f p = totalL V (evC p * hiddenC a f hf) := rfl

variable [DecidableEq I]

/-- The visible action bends upwards at most as much as the hidden couplings,
up to an error `κ`, when tested with any nonnegative symmetric table. -/
def Curved (a : Fin N) (A : I → I → ℝ) (V : Poly I N) (κ : ℝ) : Prop :=
  ∀ P : I → I → ℝ, (∀ i j, 0 ≤ P i j) → (∀ i j, P i j = P j i) →
    ∀ (d : I → Fin N → ℝ) (σ : I → Spin N),
      ∑ i, ∑ k ∈ outside a a, ∑ j, P i j * (d i k * ∑ l ∈ outside a a, d j l *
        ev (pderiv (i, k) (pderiv (j, l) V)) σ) ≤
      ∑ i, ∑ k ∈ outside a a, (∑ j, A j i * (P i j * (d i k * d i k)) +
        κ * (P i i * (d i k * d i k)))

theorem abs_second_le (i j : I) (x : I → ℝ) (hx : ∀ l, |x l| ≤ 1) :
    second A i j x ≤ mass A x := by
  refine spread_mono fun ε => ?_
  have h (l : I) : |switch ε x l| ≤ 1 := by
    rw [switch, abs_mul, abs_unit, one_mul]
    exact hx l
  rw [← mul_assoc]
  refine mul_le_of_le_one_left (Real.exp_pos _).le ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact (mul_le_mul (h i) (h j) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem first_le (hc : ∀ i, 0 ≤ c i) (i : I) (x : I → ℝ) (hx : ∀ l, |x l| ≤ 1) :
    first A c i x ≤ (∑ j, c j) * mass A x := by
  rw [first, Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (abs_second_le i j x hx) (hc j)

theorem Table.diagonal_le (M : Table A c) (hA : ∀ i j, 0 ≤ A i j) (hc : ∀ i, 0 ≤ c i) (i : I)
    (x : I → ℝ) (hx : ∀ l, |x l| ≤ 1) : M.entry i i x ≤ (∑ j, c j) * first A c i x := by
  have h := M.gram x (Pi.single i 1) hx
  have h1 : ∑ l, ∑ m, (Pi.single i 1 : I → ℝ) l * (Pi.single i 1 : I → ℝ) m * M.entry l m x =
      M.entry i i x := by
    rw [Finset.sum_eq_single i (fun l _ hl => by simp [Pi.single_eq_of_ne hl])
      (fun h => (h (Finset.mem_univ i)).elim), Finset.sum_eq_single i
        (fun l _ hl => by simp [Pi.single_eq_of_ne hl]) (fun h => (h (Finset.mem_univ i)).elim)]
    simp
  have h2 : ∑ l, (Pi.single i 1 : I → ℝ) l * first A c l x = first A c i x := by
    rw [Finset.sum_eq_single i (fun l _ hl => by simp [Pi.single_eq_of_ne hl])
      (fun h => (h (Finset.mem_univ i)).elim)]
    simp
  rw [h1, h2, sq] at h
  have h3 := mul_le_mul_of_nonneg_right (first_le (A := A) hc i x hx) (first_nonneg hA hc i x)
  refine le_of_mul_le_mul_left ?_ (mass_pos (A := A) x)
  linarith only [h, h3]

/-- The operator as a continuous reading. -/
def slantC (a : Fin N) (A : I → I → ℝ) (c : I → ℝ) (V ψ : Poly I N) : C(I → Spin N, ℝ) :=
  ⟨slant a A c V ψ, (continuous_ev _).sub ((continuous_finsetSum _ fun j _ =>
    ((continuous_first j).comp continuous_hidden).mul (continuous_ev _)).div₀
      (continuous_mass.comp continuous_hidden) fun _ => (mass_pos _).ne')⟩

theorem square_ge (M : Table A c) (hA : ∀ i j, 0 ≤ A i j) (hs : ∀ i j, A i j = A j i)
    (hc : ∀ i, 0 ≤ c i) (hκ : 0 ≤ κ) (hV : V ∈ visible I a a) (hb : Curved a A V κ)
    (hψ : ψ ∈ visible I a a) :
    ∑ i, ∑ k ∈ outside a a, (c i - κ * ∑ j, c j) *
      reading a V (first A c i) (grad ψ i k * grad ψ i k) ≤
        totalL V (hiddenC a (mass A) continuous_mass * slantC a A c V ψ ^ 2) := by
  let w := grad ψ
  let Z := hiddenC (I := I) a (mass A) continuous_mass
  let n (i : I) := hiddenC a (first A c i) (continuous_first i)
  let E (i j : I) := hiddenC a (M.entry i j) (M.continuous_entry i j)
  let H := height a c w
  let g := gain a A V w
  have rM (p : Poly I N) : reading a V (mass A) p = totalL V (evC p * Z) := rfl
  have rF (i : I) (p : Poly I N) : reading a V (first A c i) p = totalL V (evC p * n i) := rfl
  have rE (i j : I) (p : Poly I N) : reading a V (M.entry i j) p = totalL V (evC p * E i j) := rfl
  let L : C(I → Spin N, ℝ) := evC (H * H) * Z - ∑ j, evC (H * g j) * n j -
    ∑ j, (evC (g j * H) * n j - ∑ i, evC (g j * g i) * E i j)
  let R : C(I → Spin N, ℝ) := ∑ i, ∑ k ∈ outside a a, (c i • (evC (w i k * w i k) * n i) +
    ∑ j, (A j i • (evC (w i k * w i k) * E i j) - evC (bend a V w i j k) * E i j) +
      ∑ j, ∑ l ∈ outside a a, evC (pderiv (i, k) (w j l) * pderiv (i, k) (w j l)) * E j i)
  let Q : C(I → Spin N, ℝ) := ∑ i, ∑ k ∈ outside a a,
    (c i - κ * ∑ j, c j) • (evC (w i k * w i k) * n i)
  have hid : totalL V L = totalL V R := by
    have h := square_identity M hs hV hψ
    simp only [rM, rF, rE] at h
    simpa only [L, R, map_sub, map_sum, map_add, map_smul, smul_eq_mul] using h
  have hQ : ∑ i, ∑ k ∈ outside a a, (c i - κ * ∑ j, c j) *
      reading a V (first A c i) (grad ψ i k * grad ψ i k) = totalL V Q := by
    simp only [rF, Q, map_sum, map_smul, smul_eq_mul]
    rfl
  rw [hQ]
  refine (totalL_mono V (G := R) fun σ => ?_).trans (hid.symm.le.trans (totalL_mono V fun σ => ?_))
  · let x := hidden a σ
    have hx : ∀ l, |x l| ≤ 1 := abs_hidden_le σ
    have h1 := hb (fun i j => M.entry i j x) (fun i j => M.nonneg i j x hx)
      (fun i j => M.symm i j x hx) (fun i k => ev (w i k) σ) σ
    have h2 : Q σ = ∑ i, ∑ k ∈ outside a a, (c i - κ * ∑ j, c j) *
        (ev (w i k) σ * ev (w i k) σ * first A c i x) := by
      simp only [Q, ContinuousMap.sum_apply, ContinuousMap.smul_apply, ContinuousMap.mul_apply,
        evC_apply, ev_mul, smul_eq_mul]
      rfl
    have h3 : R σ = ∑ i, ∑ k ∈ outside a a, (c i * (ev (w i k) σ * ev (w i k) σ * first A c i x) +
        ∑ j, (A j i * (ev (w i k) σ * ev (w i k) σ * M.entry i j x) -
          ev (bend a V w i j k) σ * M.entry i j x) +
        ∑ j, ∑ l ∈ outside a a, ev (pderiv (i, k) (w j l)) σ * ev (pderiv (i, k) (w j l)) σ *
          M.entry j i x) := by
      simp only [R, ContinuousMap.sum_apply, ContinuousMap.smul_apply, ContinuousMap.mul_apply,
        ContinuousMap.add_apply, ContinuousMap.sub_apply, evC_apply, ev_mul, smul_eq_mul]
      rfl
    have h4 : ∑ i, ∑ k ∈ outside a a, ∑ j, ev (bend a V w i j k) σ * M.entry i j x ≤
        ∑ i, ∑ k ∈ outside a a, (∑ j, A j i * (ev (w i k) σ * ev (w i k) σ * M.entry i j x) +
          κ * (ev (w i k) σ * ev (w i k) σ * M.entry i i x)) := by
      refine le_trans (le_of_eq ?_) (h1.trans (le_of_eq ?_))
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
          Finset.sum_congr rfl fun j _ => ?_
        rw [bend, ev_mul, ev_sum, mul_comm]
        simp only [ev_mul]
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        rw [mul_comm (M.entry i i x)]
        exact congrArg (· + _) (Finset.sum_congr rfl fun j _ => by rw [mul_comm (M.entry i j x)])
    have h5 : ∑ i, ∑ k ∈ outside a a, κ * (ev (w i k) σ * ev (w i k) σ * M.entry i i x) ≤
        ∑ i, ∑ k ∈ outside a a, κ * (∑ j, c j) *
          (ev (w i k) σ * ev (w i k) σ * first A c i x) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => by
        have h6 := mul_le_mul_of_nonneg_left (M.diagonal_le hA hc i x hx)
          (mul_nonneg hκ (mul_self_nonneg (ev (w i k) σ)))
        linarith only [h6]
    have h7 : 0 ≤ ∑ i, ∑ k ∈ outside a a, ∑ j, ∑ l ∈ outside a a,
        ev (pderiv (i, k) (w j l)) σ * ev (pderiv (i, k) (w j l)) σ * M.entry j i x :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ =>
        Finset.sum_nonneg fun l _ => mul_nonneg (mul_self_nonneg _) (M.nonneg j i x hx)
    rw [h2, h3]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sub_mul] at h4 ⊢
    linarith only [h4, h5, h7]
  · let x := hidden a σ
    have hx : ∀ l, |x l| ≤ 1 := abs_hidden_le σ
    have hm : 0 < mass A x := mass_pos x
    let t := ∑ j, first A c j x * ev (g j) σ
    have h1 : L σ = ev H σ * ev H σ * mass A x - ev H σ * t - (t * ev H σ -
        ∑ j, ∑ i, ev (g j) σ * ev (g i) σ * M.entry i j x) := by
      simp only [L, ContinuousMap.sum_apply, ContinuousMap.mul_apply, ContinuousMap.sub_apply,
        evC_apply, ev_mul, Finset.sum_sub_distrib, t, Finset.mul_sum, Finset.sum_mul]
      congr 1
      · congr 1
        exact Finset.sum_congr rfl fun j _ => by
          change _ * _ * first A c j x = _
          ring
      · congr 1
        exact Finset.sum_congr rfl fun j _ => by
          change _ * _ * first A c j x = _
          ring
    have h2 : mass A x * ∑ j, ∑ i, ev (g j) σ * ev (g i) σ * M.entry i j x ≤ t ^ 2 := by
      have h3 := M.gram x (fun i => ev (g i) σ) hx
      rw [Finset.sum_comm] at h3
      refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq ?_))
      · exact congrArg _ (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring)
      · exact congrArg (· ^ 2) (Finset.sum_congr rfl fun j _ => mul_comm _ _)
    have h4 : (Z * slantC a A c V ψ ^ 2) σ = mass A x * (ev H σ - t / mass A x) ^ 2 := rfl
    have h5 : mass A x * (ev H σ - t / mass A x) ^ 2 =
        ev H σ * ev H σ * mass A x - 2 * (ev H σ * t) + t ^ 2 / mass A x := by
      field_simp
      ring
    have h6 : ∑ j, ∑ i, ev (g j) σ * ev (g i) σ * M.entry i j x ≤ t ^ 2 / mass A x := by
      rw [le_div_iff₀ hm, mul_comm]
      exact h2
    change L σ ≤ (Z * slantC a A c V ψ ^ 2) σ
    rw [h1, h4, h5]
    linarith only [h6]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign
end
