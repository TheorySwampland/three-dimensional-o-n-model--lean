module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Near.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Bond
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Convex

/-!
# Smallness beyond the first separation

The two-point estimate in the lattice chart gives a bound proportional
to the square of the record. At the opposite displacement the entrywise
sign gives a bound independent of the record. Reflection convexity joins
these estimates uniformly on every closed range of aspect ratios.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period.Near

open MeasureTheory NonGaussian

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {L R s k n : ℕ} [NeZero L] {A B C ε : ℝ}

def Flux : Prop :=
  ∀ (L : ℕ) [NeZero L], 2 ≤ L →
    K (Grid.u L) (Grid.v L) betaChi (L:Time L) 1 1 ≤ 4 * Current.standardCurvature (L-1)

theorem opposite (hf : Flux) (hL : 2 ≤ L) (ht : Current.standardCurvature (L-1) ≤ B)
    {a : Grid.B L → ℝ} (hc : 0 ≤ C) (ha : ∀ z, |a z| ≤ C) :
    K (Grid.u L) (Grid.v L) betaChi (L:Time L) a a ≤ C^2 * (4 * B) := by
  have h := K_abs_le_scaled hL (Grid.u L) (Grid.v L)
    NonGaussian.Threshold.betaChi_pos.le hc ha ha
  refine (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg C)))
  exact (hf L hL).trans (mul_le_mul_of_nonneg_left ht (by norm_num))

theorem ratio {L : ℕ} (hk : R ≤ k*s) (hn : L ≤ n*R) :
    (1 / ((n:ℝ) * k + 1)) * L ≤ (s:ℝ) := by
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),mul_comm,add_mul,one_mul]
  refine le_trans ?_ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  rw [mul_assoc]
  exact_mod_cast hn.trans (Nat.mul_le_mul_left _ hk)

def Transverse (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∀ (k n : ℕ) {C ε : ℝ}, 0 < C → 0 < ε →
    ∃ A₀ : ℝ, ∀ R s : ℕ, 3 ≤ s → R ≤ k*s → 32*s ≤ R →
    ∀ (L : ℕ) [NeZero L], 16*R ≤ L → L ≤ n*R →
    ∀ A : ℝ, A₀ ≤ A → Flow.Record ν R A →
    ∀ a b : Grid.B L → ℝ, (∀ z, |a z| ≤ C) → (∀ z, |b z| ≤ C) →
    (∀ z, z.val ∉ box (4*R) → a z = 0) → (∀ z, z.val ∉ box (4*R) → b z = 0) →
    ∀ d : ℕ, 2*s ≤ d → d ≤ L →
      |K (Grid.u L) (Grid.v L) betaChi (d:Time L) a b| ≤ ε*A^2

def Coarse (ν : ProbabilityMeasure (SpinConfiguration 2)) (B : ℝ) : Prop :=
  ∀ R : ℕ, 1 ≤ R → ∀ A : ℝ, Flow.Record ν R A →
    ∀ (L : ℕ) [NeZero L], 16*R ≤ L → Control L R B A

theorem small_of_coarse (ht : Current.BoundedTwist)
    (hf : Flux) (hB : 0 < B) (hlocal : Coarse ν B) : Transverse ν := by
  intro k n C ε hc he
  obtain ⟨D,hD,hcurv⟩ := ht
  let T := max (factor k B C) (C^2 * (4 * D))
  have hT : 0 < T := lt_of_lt_of_le (by positivity : 0 < C^2 * (4 * D)) (le_max_right ..)
  obtain ⟨A₀,_,hgain⟩ := K_small (by positivity : 0 < 1 / ((n:ℝ)*k + 1)) hT he
  refine ⟨A₀, ?_⟩
  intro R s hs hk hsR L _ hL hn A ha hh a b ha' hb' ha₀ hb₀ d hd hd'
  have hu := hlocal R (by omega) A hh L hL
  have short (w : Grid.B L → ℝ) (hw : ∀ z, |w z| ≤ C)
      (hw₀ : ∀ z, z.val ∉ box (4*R) → w z = 0) :
      K (Grid.u L) (Grid.v L) betaChi (s:Time L) w w ≤ T*A^2 :=
    (le_abs_self _).trans ((bound hu hB.le hc.le hs hk hsR hw hw hw₀ hw₀).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _)))
  have far (w : Grid.B L → ℝ) (hw : ∀ z, |w z| ≤ C) :
      K (Grid.u L) (Grid.v L) betaChi (L:Time L) w w ≤ T :=
    (opposite hf (by omega) (hcurv (L-1) (by omega)) hc.le hw).trans (le_max_right ..)
  exact hgain _ _ L (Grid.u L) (Grid.v L) betaChi NonGaussian.Threshold.betaChi_pos.le s d hs (ratio hk hn)
    hd hd' A ha a b (short a ha' ha₀) (short b hb' hb₀) (far a ha') (far b hb')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period.Near
end
