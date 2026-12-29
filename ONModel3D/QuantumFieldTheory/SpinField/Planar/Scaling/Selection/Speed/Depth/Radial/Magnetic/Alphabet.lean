module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Law

/-! A continuous functional on the tests gives a bounded table on the
original alphabet. Positive weights control the tail and any prescribed
countable family of growth bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Alphabet

open Filter Reference Meet.Reading BoundedContinuousFunction
open Chain.Scale
open scoped Classical Topology Chain.Scale.Nearby

variable {A : Type} [Fintype A] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (B : Tests A E) (c : Letter.Pattern A → ℝ)

/-- Read a linear functional as a bounded weighted table of its cylinder tests. -/
def read (hc : ∀ x, 0 < c x) (h : ∀ x, c x * ‖B.word x.1 x.2‖ ≤ 1) : (E →L[ℝ] ℝ) →L[ℝ] Nearby.TableSpace A := by
  let f (Y : E →L[ℝ] ℝ) (x : Letter.Pattern A) := c x * Y (B.word x.1 x.2)
  have hf (Y : E →L[ℝ] ℝ) (x : Letter.Pattern A) : ‖f Y x‖ ≤ ‖Y‖ := by
    change ‖c x * Y (B.word x.1 x.2)‖ ≤ ‖Y‖
    rw [norm_mul,Real.norm_of_nonneg (hc x).le]
    calc
      c x * ‖Y (B.word x.1 x.2)‖ ≤ c x * (‖Y‖ * ‖B.word x.1 x.2‖) :=
        mul_le_mul_of_nonneg_left (Y.le_opNorm _) (hc x).le
      _ = c x * ‖B.word x.1 x.2‖ * ‖Y‖ := by rw [mul_comm ‖Y‖ ‖B.word x.1 x.2‖,← mul_assoc]
      _ ≤ ‖Y‖ := mul_le_of_le_one_left (norm_nonneg _) (h x)
  let L : (E →L[ℝ] ℝ) →ₗ[ℝ] Nearby.TableSpace A :=
    { toFun := fun Y => ofNormedAddCommGroupDiscrete (f Y) ‖Y‖ (hf Y)
      map_add' := by
        intro U V
        ext x
        exact mul_add (c x) (U (B.word x.1 x.2)) (V (B.word x.1 x.2))
      map_smul' := by
        intro a Y
        ext x
        exact mul_left_comm (c x) a (Y (B.word x.1 x.2)) }
  exact L.mkContinuous 1 fun Y => (BoundedContinuousFunction.norm_le (norm_nonneg Y)).mpr
    (hf Y) |>.trans_eq (one_mul _).symm

variable (hc : ∀ x, 0 < c x) (h : ∀ x, c x * ‖B.word x.1 x.2‖ ≤ 1)

theorem read_apply (Y : E →L[ℝ] ℝ) (x : Letter.Pattern A) :
    read B c hc h Y x = c x * Y (B.word x.1 x.2) := rfl

theorem read_law [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} (hc' : ∀ x, c x ≤ 1) (Q : Sample B q) :
    read B c hc h Q.law = Nearby.table c hc hc' q := by
  ext x
  simp only [read_apply,Nearby.table_apply,Q.law_word,Letter.frequency]

/-- There are positive weights with a vanishing weighted test norm
and a finite bound on each of the prescribed growth functions. -/
theorem weights (g : ℕ → Letter.Pattern A → ℝ) :
    ∃ c : Letter.Pattern A → ℝ,
      (∀ x, 0 < c x) ∧ (∀ x, c x ≤ 1) ∧ (∀ x, c x * ‖B.word x.1 x.2‖ ≤ 1) ∧
      Tendsto (fun x => c x * ‖B.word x.1 x.2‖) cofinite (𝓝 0) ∧
      ∀ k, ∃ D ≥ (0 : ℝ), ∀ x, c x * g k x ≤ D := by
  obtain ⟨e,he⟩ := Countable.exists_injective_nat (Letter.Pattern A)
  let p (x : Letter.Pattern A) : ℝ := (e x : ℝ) + 1
  let d (x : Letter.Pattern A) : ℝ :=
    1 + ‖B.word x.1 x.2‖ + ∑ k ∈ Finset.range (e x + 1), |g k x|
  let c (x : Letter.Pattern A) := (p x * d x)⁻¹
  have hp (x) : 1 ≤ p x := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hsum (x : Letter.Pattern A) :
      0 ≤ ∑ k ∈ Finset.range (e x + 1), |g k x| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hd₁ (x) : 1 ≤ d x :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (le_add_of_nonneg_right (hsum x))
  have hd (x) : 0 < d x := zero_lt_one.trans_le (hd₁ x)
  have hc₀ (x) : 0 < c x := inv_pos.mpr (mul_pos (zero_lt_one.trans_le (hp x)) (hd x))
  have hbound (x) {b : ℝ} (hb : b ≤ d x) : c x * b ≤ (p x)⁻¹ := by
    refine (mul_le_mul_of_nonneg_left hb (hc₀ x).le).trans_eq ?_
    change (p x * d x)⁻¹ * d x = _
    rw [mul_inv,mul_assoc,inv_mul_cancel₀ (hd x).ne',mul_one]
  have hc₁ (x) : c x ≤ 1 := by
    simpa only [mul_one] using (hbound x (hd₁ x)).trans (inv_le_one_of_one_le₀ (hp x))
  have hword (x) : c x * ‖B.word x.1 x.2‖ ≤ (p x)⁻¹ := by
    apply hbound
    exact (le_add_of_nonneg_left zero_le_one).trans
      (le_add_of_nonneg_right (hsum x))
  have ht : Tendsto e cofinite atTop := Nat.cofinite_eq_atTop ▸ he.tendsto_cofinite
  have hp₀ : Tendsto (fun x => (p x)⁻¹) cofinite (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp ht))
  refine ⟨c,hc₀,hc₁,fun x => (hword x).trans (inv_le_one_of_one_le₀ (hp x)),
    squeeze_zero (fun x => mul_nonneg (hc₀ x).le (norm_nonneg _)) hword hp₀,?_⟩
  intro k
  have hk : ∀ᶠ x in cofinite, k ≤ e x := ht.eventually (eventually_ge_atTop k)
  obtain ⟨D,hD⟩ := ((eventually_cofinite.mp hk).image (fun x => c x * g k x)).bddAbove
  refine ⟨max D 1,zero_le_one.trans (le_max_right _ _),fun x => ?_⟩
  by_cases hx : k ≤ e x
  · have hb : g k x ≤ d x := by
      have hs : |g k x| ≤ ∑ j ∈ Finset.range (e x + 1), |g j x| :=
        Finset.single_le_sum (f := fun j => |g j x|) (fun _ _ => abs_nonneg _)
          (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hx))
      exact (le_abs_self _).trans (hs.trans
        (le_add_of_nonneg_left (add_nonneg zero_le_one (norm_nonneg _))))
    exact (hbound x hb).trans ((inv_le_one_of_one_le₀ (hp x)).trans (le_max_right _ _))
  · exact (hD (Set.mem_image_of_mem _ hx)).trans (le_max_left _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Alphabet
end
