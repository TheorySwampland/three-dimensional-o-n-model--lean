module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Annulus.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signed

/-! The annulus matching error upgrades bounded report estimates to arbitrary wall tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Annulus

open Filter MeasureTheory Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap Stress.Fixed.Gap.Report
open scoped Topology

local notation "Ω" => SpinConfiguration 2

private theorem sqrt_add_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a+b) ≤ Real.sqrt a+Real.sqrt b := by
  have h : a+b ≤ (Real.sqrt a+Real.sqrt b)^2 := by
    nlinarith only [Real.sq_sqrt ha,Real.sq_sqrt hb,
      mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
  exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (by positivity))

variable {ν : ProbabilityMeasure Ω} {X : ℕ → Observable} {s t N m : ℕ → ℕ}
  {B C D P : ℝ} {noise : ProbabilityMeasure ℝ}
  {a : ∀ k : ℕ, ℕ → Fin (m k) → Site → SpinSpace 2}

private theorem signed_unit (hν : IsFreeBoundaryState betaChi ν)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) (hP : 0 ≤ P)
    (hgeo : ∀ᶠ i in atTop, 0 < t i ∧ t i ≤ s i ∧ 256*s i < N i ∧ N i ≤ 2*(256*s i))
    (hweights : ∀ᶠ i in atTop, InnerBound 256 (s i) (t i) C ∧ OuterBound ν (256*s i) D)
    (hX : ∀ᶠ i in atTop, IsBoundedObservable (X i) ∧ DependsOn (X i) (box (t i) : Set Site) ∧
      prediction (X i) (t i) ≤ P)
    (hmatch : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∀ᶠ i in atTop,
      ∃ π : ProbabilityMeasure (Pattern 2 (annulus 256 (s i))),
        IsAnnulusLaw 256 (s i) π ∧ matchingError 256 (s i) π noise (a k i) ≤ δ)
    (hprobe : ∀ k ε, 0 < ε → ∀ᶠ i in atTop, ∀ w : (Fin (m k) → ℝ) → ℝ, Test w 1 →
      |pairing ν (X i) (average 256 (s i) noise (a k i) w)| ≤
        B*Cube.l2 ν.toMeasure (average 256 (s i) noise (a k i) w)+ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ H : Observable, Test H 1 → DependsOn H (cubeWall (N i) : Set Site) →
      |pairing ν (X i) H| ≤ B*Cube.l2 ν.toMeasure H+ε := by
  let K := 1+B+4*(C*P*D)+4*(C*D)
  have hK : 0 < K := by dsimp [K]; positivity
  let e := min 1 (ε/(4*K))
  have he : 0 < e := lt_min one_pos (by positivity)
  have he₁ : e ≤ 1 := min_le_left ..
  have heK : K*e ≤ ε/4 := by
    have he' : e ≤ ε/(4*K) := min_le_right ..
    have hb := (le_div_iff₀ (show 0 < 4*K by positivity)).mp he'
    linarith only [hb]
  let δ := e^2/K
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδK : K*δ = e^2 := by dsimp [δ]; rw [← mul_div_assoc,mul_div_cancel_left₀ _ hK.ne']
  have hbe : B*e ≤ ε/4 := (mul_le_mul_of_nonneg_right
    (show B ≤ K by
      dsimp [K]
      have h₁ : 0 ≤ C*P*D := by positivity
      have h₂ : 0 ≤ C*D := by positivity
      linarith only [h₁,h₂]) he.le).trans heK
  have hδpair : 4*(C*P*D)*δ ≤ ε/4 := by
    have hk : 4*(C*P*D) ≤ K := by
      dsimp [K]
      have h₂ : 0 ≤ C*D := by positivity
      linarith only [hB,h₂]
    have hk₁ := mul_le_mul_of_nonneg_right hk hδ.le
    have hk₂ := mul_le_mul_of_nonneg_right he₁ he.le
    rw [hδK] at hk₁
    have hK₁ : 1 ≤ K := by
      dsimp [K]
      have h₁ : 0 ≤ C*P*D := by positivity
      have h₂ : 0 ≤ C*D := by positivity
      linarith only [hB,h₁,h₂]
    have hk₃ := mul_le_mul_of_nonneg_right hK₁ he.le
    linarith only [hk₁,hk₂,hk₃,heK]
  have hδsq : 4*(C*D)*δ ≤ e^2 := by
    have hk : 4*(C*D) ≤ K := by
      dsimp [K]
      have h₁ : 0 ≤ C*P*D := by positivity
      linarith only [hB,h₁]
    exact (mul_le_mul_of_nonneg_right hk hδ.le).trans_eq hδK
  obtain ⟨k,hk⟩ := (hmatch δ hδ).exists
  filter_upwards [hgeo,hweights,hX,hk,hprobe k (ε/2) (half_pos hε)]
    with i hi hw hx hm hp H hH hHwall
  obtain ⟨π,hπ,herror⟩ := hm
  have herr₀ : 0 ≤ matchingError 256 (s i) π noise (a k i) :=
    integral_nonneg fun _ => div_nonneg tvDist_nonneg (by norm_num)
  obtain ⟨w,hw₁,hpair,hsq⟩ := wall hν hπ (by decide) hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
    hC hD hw.1 hw.2 hx.1 hx.2.1 hH hHwall
  have hcost : 4*(C*prediction (X i) (t i)*D)*matchingError 256 (s i) π noise (a k i) ≤ ε/4 :=
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx.2.2 hC) hD)
        (by norm_num)) herr₀).trans
      (mul_le_mul_of_nonneg_left herror (by positivity))).trans hδpair
  have hsquare : Cube.l2 ν.toMeasure (average 256 (s i) noise (a k i) w) ≤
      Cube.l2 ν.toMeasure H+e := by
    have he' := (mul_le_mul_of_nonneg_left herror (show 0 ≤ 4*(C*D) by positivity)).trans hδsq
    unfold Cube.l2
    refine (Real.sqrt_le_sqrt (hsq.trans (add_le_add (le_refl _) he'))).trans ?_
    have hn : 0 ≤ ∫ σ, H σ^2 ∂ν.toMeasure := integral_nonneg fun _ => sq_nonneg _
    exact (sqrt_add_bound hn (sq_nonneg e)).trans_eq (by rw [Real.sqrt_sq he.le])
  have hprobe' := hp w hw₁
  calc
    |pairing ν (X i) H| ≤ |pairing ν (X i) H - pairing ν (X i) (average 256 (s i) noise (a k i) w)| +
        |pairing ν (X i) (average 256 (s i) noise (a k i) w)| := by
      have ht (x y : ℝ) : |x| ≤ |x-y|+|y| := by
        simpa only [sub_add_cancel] using abs_add_le (x-y) y
      exact ht _ _
    _ ≤ ε/4+(B*(Cube.l2 ν.toMeasure H+e)+ε/2) :=
      add_le_add (hpair.trans hcost)
        (hprobe'.trans (add_le_add (mul_le_mul_of_nonneg_left hsquare hB) (le_refl _)))
    _ ≤ _ := by linarith only [hbe]

/-- On a fixed annulus ratio, uniform bounded report estimates imply the signed wall estimate. -/
theorem signed (hν : IsFreeBoundaryState betaChi ν)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) (hP : 0 ≤ P)
    (hgeo : ∀ᶠ i in atTop, 0 < t i ∧ t i ≤ s i ∧ 256*s i < N i ∧ N i ≤ 2*(256*s i))
    (hweights : ∀ᶠ i in atTop, InnerBound 256 (s i) (t i) C ∧ OuterBound ν (256*s i) D)
    (hX : ∀ᶠ i in atTop, IsBoundedObservable (X i) ∧ DependsOn (X i) (box (t i) : Set Site) ∧
      prediction (X i) (t i) ≤ P)
    (hmatch : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∀ᶠ i in atTop,
      ∃ π : ProbabilityMeasure (Pattern 2 (annulus 256 (s i))),
        IsAnnulusLaw 256 (s i) π ∧ matchingError 256 (s i) π noise (a k i) ≤ δ)
    (hprobe : ∀ k ε, 0 < ε → ∀ᶠ i in atTop, ∀ w : (Fin (m k) → ℝ) → ℝ, Test w 1 →
      |pairing ν (X i) (average 256 (s i) noise (a k i) w)| ≤
        B*Cube.l2 ν.toMeasure (average 256 (s i) noise (a k i) w)+ε) :
    Signed ν X N B := by
  intro M ε hε
  let K := max 1 M
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left ..)
  have hε' : 0 < ε/K := div_pos hε hK
  filter_upwards [signed_unit hν hB hC hD hP hgeo hweights hX hmatch hprobe hε']
    with i hi H hH hbound hwall
  let H₀ : Observable := fun σ => H σ/K
  have hunit : Test H₀ 1 := by
    refine ⟨hH.1.div_const K,fun σ => ?_⟩
    change |H σ/K| ≤ 1
    rw [abs_div,abs_of_nonneg hK.le,div_le_one hK]
    exact (hbound σ).trans (le_max_right ..)
  have hwall' : DependsOn H₀ (cubeWall (N i) : Set Site) :=
    fun _ _ he => congrArg (·/K) (hwall he)
  have h := hi H₀ hunit hwall'
  have heq : H = fun σ => K*H₀ σ := by
    funext σ
    dsimp only [H₀]
    rw [mul_comm,div_mul_cancel₀ _ hK.ne']
  have hpair : pairing ν (X i) H = K*pairing ν (X i) H₀ := by
    rw [pairing,pairing,← integral_const_mul]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    dsimp only
    rw [congrFun heq σ]
    ring
  have hl₂ : Cube.l2 ν.toMeasure H = K*Cube.l2 ν.toMeasure H₀ := by
    rw [heq]
    unfold Cube.l2
    simp_rw [mul_pow,integral_const_mul,Real.sqrt_mul (sq_nonneg K),Real.sqrt_sq hK.le]
  change |pairing ν (X i) H| ≤ _
  rw [hpair,hl₂,abs_mul,abs_of_nonneg hK.le]
  refine (mul_le_mul_of_nonneg_left h hK.le).trans_eq ?_
  rw [mul_add,← mul_div_assoc,mul_div_cancel_left₀ _ hK.ne']
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Annulus
