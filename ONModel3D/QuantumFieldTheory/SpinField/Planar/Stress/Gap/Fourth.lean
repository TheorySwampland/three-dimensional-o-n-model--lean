module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Peak

/-!
# Disappearance below the four-arm exponent

Use a fixed small physical radius before taking the mesh limit.
The admissible exponent is strictly smaller than the power of the
loss on the cut graph. No rate of convergence of the vacuum readings
is used.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

namespace Gap

open Construction
open QFTInfra.Lattice.MaximalCorrelation (translate)

variable {ν q : ProbabilityMeasure (SpinConfiguration 2)} {t s L : ℕ}
    {X H : Observable} {C a p : ℝ}

/-- The middle wall has radius `64*t`. Only the event estimate on
this wall uses the arm exponent. -/
def CutControl (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : ℝ) : Prop :=
  ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ t : ℕ in atTop, ∀ L : ℕ, 64 * (64 * t) ≤ L →
    ∃ q Q ρ, ExteriorWallBound ν q 0 t C ∧ CutChange ν q Q (64 * t) L ρ C ∧
      WallLoss q Q (64 * t) D (D * ((t : ℝ) / L) ^ a)

/-- A single scale step from the full lattice to the free box. -/
def Fourth (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : ℝ) : Prop :=
  ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ t : ℕ in atTop, ∀ L : ℕ, 64 * (64 * t) ≤ L →
    ∀ X, IsBoundedObservable X → DependsOn X (box t : Set Site) →
      prediction X L ≤ A * vacuum ν X t + B * ((t : ℝ) / L) ^ a * prediction X t

theorem CutControl.fourth (hc : CutControl ν a) (hν : IsFreeBoundaryState betaChi ν) :
    Fourth ν a := by
  obtain ⟨C, D, hC, hD, h⟩ := hc
  refine ⟨C * D, C * (C * D), by positivity, by positivity, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with t ht ht' L hL X hX hx
  obtain ⟨_, _, _, hcut, hchange, hloss⟩ := ht L hL
  refine (hchange.prediction_le hν hC.le hD.le hloss ht' (by omega) (by omega)
    hcut hX hx).trans_eq ?_
  ring

/-- A general insertion for the lower layers of a separated limit.
Its components need not be in either cubic spin-two type. -/
structure PointSource (n : ℕ → ℕ) where
  X : ℕ → Observable
  r : ℕ → ℕ
  bounded : ∀ j, IsBoundedObservable (X j)
  support : ∀ j, DependsOn (X j) (box (r j) : Set Site)
  shrinks : ∀ K : ℕ, ∀ᶠ j in atTop, K * r j ≤ n j

variable {n : ℕ → ℕ} {c : Part} {V : PointSource n} {u : ℝ}

def Local.source (Z : Local c n) : PointSource n :=
  ⟨Z.X, Z.r, Z.bounded, Z.support, Z.shrinks⟩

namespace PointSource

def Degree (V : PointSource n) (p : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ᶠ j in atTop,
    prediction (V.X j) ⌊u * n j⌋₊ ≤ C * u ^ (-p)

def Invisible (V : PointSource n) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (Q : Tests) : Prop :=
  ∀ m : ℕ, ∀ d : ℝ, 0 < d → ∀ᶠ j in atTop, Quiet ν Q m (n j) (V.X j) d

/-- All sufficiently small vacuum walls fail to see this insertion. -/
def Silent (V : PointSource n) (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∀ᶠ u : ℝ in 𝓝[>] 0, Tendsto (fun j => vacuum ν (V.X j) ⌊u * n j⌋₊) atTop (𝓝 0)

theorem support_fraction (V : PointSource n) (hu : 0 < u) :
    ∀ᶠ j in atTop, V.r j ≤ ⌊u * n j⌋₊ := by
  obtain ⟨K, hK⟩ := exists_nat_gt u⁻¹
  have hku : 1 ≤ u * K := by simpa only [mul_comm] using (inv_le_iff_one_le_mul₀ hu).mp hK.le
  filter_upwards [V.shrinks K] with j hj
  apply Nat.le_floor
  calc
    _ ≤ u * K * (V.r j : ℝ) := le_mul_of_one_le_left (by positivity) hku
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj) hu.le

end PointSource

theorem Local.Degree.source {Z : Local c n} (hZ : Z.Degree p) : Z.source.Degree p := by
  obtain ⟨C, hC, h⟩ := hZ
  refine ⟨C, hC, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with u hu hu'
  exact h u hu hu'

/-- Choose a single inner physical radius so that the event loss times
the prediction there is small. The choice can also satisfy an arbitrary
eventual restriction on that radius. -/
theorem PointSource.Degree.chooseStep (hd : V.Degree p)
    (hn : Tendsto n atTop atTop) (ha : 0 < a) (hp : p < a) (hu : 0 < u)
    (T : ℕ) {B d : ℝ} (hB : 0 < B) (hd' : 0 < d)
    {P : ℝ → Prop} (hv : ∀ᶠ v in 𝓝[>] 0, P v) :
    ∃ v C : ℝ, 0 < v ∧ 0 < C ∧ P v ∧ ∀ᶠ j in atTop,
      let t := ⌊v * n j⌋₊
      let L := ⌊u * n j⌋₊
      V.r j ≤ t ∧ T * t ≤ L ∧ prediction (V.X j) t ≤ C ∧
        B * ((t : ℝ) / L) ^ a * prediction (V.X j) t < d := by
  obtain ⟨C, hC, hpred⟩ := hd
  have h₀ : Tendsto (fun v : ℝ => v) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hpow := h₀.rpow_const (Or.inr (sub_nonneg.mpr hp.le))
  rw [Real.zero_rpow (sub_pos.mpr hp).ne'] at hpow
  have he := hpow.const_mul (B * (2 / u) ^ a * C)
  rw [mul_zero] at he
  have hfrac := h₀.const_mul ((T : ℝ) * 2 / u)
  rw [mul_zero] at hfrac
  obtain ⟨v, hv', hvac, hsmall, hc, he'⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    (hv.and (hpred.and ((hfrac.eventually_le_const zero_lt_one).and
      (he.eventually_lt_const hd'))))).exists
  have hvp : 0 < v := hv'
  refine ⟨v, C * v ^ (-p), hvp, by positivity, hvac, ?_⟩
  filter_upwards [hsmall, V.support_fraction hvp,
    (fraction_grows hn hu).eventually (eventually_ge_atTop 1)] with j h₂ hr hL
  let L := ⌊u * n j⌋₊
  let t := ⌊v * n j⌋₊
  have hLp : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hl : (n j : ℝ) ≤ 2 / u * L := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hu, mul_comm (n j : ℝ)]
    have h := Nat.lt_floor_add_one (u * n j)
    change u * n j < (L : ℝ) + 1 at h
    linarith
  have ht : (t : ℝ) ≤ (2 / u * v) * (L : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hl hvp.le
    rw [mul_left_comm, ← mul_assoc] at h
    exact (Nat.floor_le (by positivity : 0 ≤ v * n j)).trans h
  have hf : T * t ≤ L := by
    have hf' : T * (2 / u * v) ≤ 1 := by convert hc using 1; ring
    have hi := (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg T)).trans
      ((mul_assoc _ _ _).symm.le.trans (mul_le_of_le_one_left (by positivity) hf'))
    exact_mod_cast hi
  have hratio := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ t / (L : ℝ))
    ((div_le_iff₀ (show 0 < (L : ℝ) by linarith)).mpr ht) ha.le
  rw [Real.mul_rpow (by positivity) hvp.le] at hratio
  refine ⟨hr, hf, h₂, ?_⟩
  have htail : B * ((t : ℝ) / L) ^ a * prediction (V.X j) t < d := by
    refine lt_of_le_of_lt (mul_le_mul (mul_le_mul_of_nonneg_left hratio hB.le)
      h₂ (prediction_nonneg _ _) (by positivity)) ?_
    rw [sub_eq_add_neg, Real.rpow_add hvp] at he'
    convert he' using 1
    ring
  exact htail

/-- Null vacuum readings plus a strict power saving imply vanishing
of the free prediction at any fixed positive physical radius. -/
theorem Fourth.prediction_zero (h4 : Fourth ν a) (ha : 0 < a) (hp : p < a)
    (hn : Tendsto n atTop atTop) (hd : V.Degree p) (hv : V.Silent ν) (hu : 0 < u) :
    Tendsto (fun j => prediction (V.X j) ⌊u * n j⌋₊) atTop (𝓝 0) := by
  obtain ⟨A, B, hA, hB, hstep⟩ := h4
  refine Metric.tendsto_nhds.mpr fun d hd' => ?_
  obtain ⟨v, _, hvp, _, hvac, he⟩ :=
    hd.chooseStep hn ha hp hu (64 * 64) hB (half_pos hd') hv
  have hinit := hvac.const_mul A
  rw [mul_zero] at hinit
  filter_upwards [hinit.eventually_le_const (half_pos hd'), he,
    (fraction_grows hn hvp).eventually hstep] with j h₁ hj hs
  obtain ⟨hr, hf, _, htail⟩ := hj
  rw [mul_assoc] at hf
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (prediction_nonneg _ _)]
  exact (hs _ hf _ (V.bounded j) (dependsOn_box_mono hr (V.support j))).trans_lt
    ((add_lt_add_of_le_of_lt h₁ htail).trans_eq (add_halves _))

end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
