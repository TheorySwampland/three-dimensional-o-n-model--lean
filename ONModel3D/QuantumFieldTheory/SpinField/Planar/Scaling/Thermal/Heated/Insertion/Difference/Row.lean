module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference.All
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Magnetic

/-! The covariance of a difference of a bond with separated spins in a row. At
a separation beyond the scale of heating every unit difference gains one
inverse power of the separation, in the units of the scale of heating. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed hiding gibbsAverage gibbsAverage_finite
open Exterior (spin)
open Heat.Sign (charge coefficient)
open Dose (OneArm)
open Dose.Prediction (Clear)
open Detect (Row prediction)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

variable {ν : State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S} {n : ℕ}

/-- The normalized pairing of an observable at the site b with a word. -/
def paired (ν : State) (S : LatticeFamily) (p : RealTest) (μ : State) (R : ℕ) (hR : 0 < R)
    (s : Fin n → Bool) (x : Fin n → Site) (X : Observable) (b : Site) : ℝ :=
  (probeUnit ν S p (reciprocal R hR)).val^n * (Unit.p ν R)⁻¹ *
    ∫ σ, X (moveSpin b σ) * Heat.cosine (charge s x) σ ∂μ.toMeasure

theorem paired_reading (μ : State) (R : ℕ) (hR : 0 < R) (s : Fin n → Bool) (x : Fin n → Site) :
    Reading (paired ν S p μ R hR s x) := by
  constructor
  · intro X Y b hX hY
    have hi {Z : Observable} (hZ : Continuous Z) : Integrable
        (fun σ => Z (moveSpin b σ) * Heat.cosine (charge s x) σ) μ.toMeasure :=
      ((hZ.comp (continuous_shift b)).mul (Heat.cosine _).continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    unfold paired
    rw [← mul_sub,← integral_sub (hi hX) (hi hY)]
    refine congrArg _ (integral_congr_ae (.of_forall fun σ => ?_))
    exact sub_mul _ _ _
  intro X a b
  unfold paired
  refine congrArg _ (integral_congr_ae (.of_forall fun σ => ?_))
  change X (moveSpin a (moveSpin b σ)) * _ = X (moveSpin (b+a) σ) * _
  congr 2
  funext z
  change σ (b + (a + z)) = σ (b + a + z)
  rw [add_assoc]

/-- The centered bond in the pairing is the bond in the covariance. -/
theorem paired_bond {β : ℝ} {μ : State} (hμ : Row β μ) (R : ℕ) (hR : 0 < R) (s : Fin n → Bool)
    (x : Fin n → Site) (d : Fin 3) (b : Site) :
    paired ν S p μ R hR s x (centered μ d) b =
      (probeUnit ν S p (reciprocal R hR)).val^n * (Unit.p ν R)⁻¹ *
        ProbabilityTheory.covariance (Heat.cosine (charge s x)) (bondValue 2 (b,d)) μ.toMeasure := by
  let W := Heat.cosine (charge s x)
  have hL (F : C(SpinConfiguration 2,ℝ)) : MemLp F 2 μ.toMeasure :=
    F.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hi (F : C(SpinConfiguration 2,ℝ)) : Integrable F μ.toMeasure :=
    F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hmean : ∫ σ, bondValue 2 (0,d) σ ∂μ.toMeasure = ∫ σ, bondValue 2 (b,d) σ ∂μ.toMeasure := by
    have h := hμ.integral_translate b (bondValue 2 (0,d)).continuous.measurable
    rw [← h]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp [bondValue_apply,target,moveSpin]
  have hm (σ) : centered μ d (moveSpin b σ) * W σ =
      W σ * bondValue 2 (b,d) σ - (∫ η, bondValue 2 (b,d) η ∂μ.toMeasure) * W σ := by
    rw [← hmean]
    simp only [centered,bondValue_apply,target,moveSpin,add_zero,zero_add]
    ring
  have h₁ : Integrable (fun σ => W σ * bondValue 2 (b,d) σ) μ.toMeasure := hi (W * bondValue 2 (b,d))
  unfold paired
  refine congrArg _ ?_
  change ∫ σ, centered μ d (moveSpin b σ) * W σ ∂μ.toMeasure = _
  simp only [hm]
  rw [ProbabilityTheory.covariance_eq_sub (hL W) (hL (bondValue 2 (b,d))),
    integral_sub h₁ ((hi W).const_mul _),integral_const_mul,
    mul_comm (∫ η, bondValue 2 (b,d) η ∂μ.toMeasure)]
  rfl

private theorem uniform {T : ℝ} (hd : ∀ α : Fin 3 → ℕ, Decays ν T α) (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∀ α : Fin 3 → ℕ, order α = K →
      ∀ n : ℕ, 0 < n → ∀ t ∈ Set.Icc 0 T, ∀ μ : State,
        Row (temperature betaChi (Unit.T ν) n t) μ → ∀ (d : Fin 3) (L : ℕ), r₀ ≤ L →
          (L:ℝ)^K * prediction (temperature betaChi (Unit.T ν) n t)
            (several α (centered μ d)) L ≤ C * frozen ν n L := by
  choose C hC r hr h using hd
  let s : Finset (Fin 3 → ℕ) := Fintype.piFinset fun _ => Finset.range (K+1)
  have hs (α : Fin 3 → ℕ) (hα : order α = K) : α ∈ s := by
    refine Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_
    unfold order at hα
    fin_cases i <;> simp <;> omega
  refine ⟨∑ α ∈ s, C α,?_,∑ α ∈ s, r α,?_,?_⟩
  · exact Finset.sum_pos (fun α _ => hC α) ⟨Pi.single 0 K,hs _ (by simp [order])⟩
  · exact (hr _).trans (Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _)
      (hs (Pi.single 0 K) (by simp [order])))
  intro α hα n hn t ht μ hμ d L hL
  have h₁ := h α n hn t ht μ hμ d L ((Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _)
    (hs α hα)).trans hL)
  rw [hα] at h₁
  refine h₁.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := C) (fun a _ => (hC a).le) (hs α hα)) (Real.sqrt_nonneg _))

/-- All unit differences of order K at a separation of at least 8r+2. -/
theorem paired_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : OneArm ν) {T : ℝ} (hd : ∀ α : Fin 3 → ℕ, Decays ν T α) (n K : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∀ᶠ R : ℕ in atTop, ∀ hR : 0 < R, ∀ t ∈ Set.Icc 0 T,
      ∀ μ : State, Row (temperature betaChi (Unit.T ν) R t) μ →
      ∀ (s : Fin n → Bool) (x : Fin n → Site) (b : Site) (r : ℕ), r₀ ≤ r → R ≤ r →
        (∀ i, 8*(r:ℝ)+2 < dist b (x i)) → (∀ i j, i ≠ j → 8*(r:ℝ)+2 < dist (x i) (x j)) →
        ∀ α : Fin 3 → ℕ, order α = K → ∀ d : Fin 3,
          (r:ℝ)^K * |paired ν S p μ R hR s x (several α (centered μ d)) b| ≤ M := by
  obtain ⟨C,hC,r₁,_,h⟩ := uniform hd K
  obtain ⟨A,hA,hspin⟩ := spin_factor hν hS hp ha one_pos le_rfl
  obtain ⟨C₂,_,hC₂,_,hrow,_,_⟩ := truncates
  have hC₂₀ : 0 < C₂ := zero_lt_one.trans_le hC₂
  refine ⟨2^n * (C₂ * C * (C₂*A)^n),by positivity,r₁+K+1,by omega,?_⟩
  filter_upwards [hspin] with R hs hR t ht μ hμ s x b r hr hRr hb hx α hα d
  let β := temperature betaChi (Unit.T ν) R t
  let X := several α (centered μ d)
  have hXc : Continuous X := several_continuous (centered_continuous μ d) α
  have hXd : DependsOn X (box r : Set Site) :=
    dependsOn_box_mono (by omega) (several_depends (centered_depends μ d) α)
  have hr₀ : 0 < r := by omega
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr₀
  have hP := Unit.p_pos hν R
  have hpred : (r:ℝ)^K * prediction β X r ≤ C * Unit.p ν R := by
    have := h α hα R hR t ht μ hμ d r (by omega)
    rwa [frozen,min_eq_right hRr] at this
  have hY (c : Fin 2) : Factor β (spin ν S p R hR c) r A :=
    hs hR β ⟨hμ.pos.le,hμ.le⟩ c r (by rw [one_mul]; exact Nat.cast_le.mpr hRr)
  let y : Fin (n+1) → Site := Fin.cons b x
  have hy : Clear y (fun _ => r) Finset.univ := by
    intro i _
    refine ⟨hr₀,fun j hij => ?_⟩
    have he : 4*(r:ℝ) + 4*r + 2 = 8*r + 2 := by ring
    rw [he]
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact (hij rfl).elim
      | succ j => simpa [y] using hb j
    | succ i =>
      induction j using Fin.cases with
      | zero => rw [dist_comm]; simpa [y] using hb i
      | succ j => simpa [y] using hx i j (fun hh => hij (congrArg Fin.succ hh))
  have hword (l : Fin n → Fin 2) : |∫ σ, X (moveSpin b σ) *
      ∏ j, spin ν S p R hR (l j) (moveSpin (x j) σ) ∂μ.toMeasure| ≤
        (C₂ * prediction β X r) * (C₂*A)^n := by
    let F : Fin (n+1) → Observable := Fin.cons X fun j => spin ν S p R hR (l j)
    have hb' := (hrow β μ hμ (Finset.univ.biUnion fun j => StatisticalMechanics.move (y j) (box (4*r)))).bound (F := F) hy
      (fun j => Finset.subset_biUnion_of_mem (fun j => StatisticalMechanics.move (y j) (box (4*r))) (Finset.mem_univ j))
      (fun j => by
        induction j using Fin.cases with
        | zero => exact .of_continuous hXc
        | succ j => exact (hY (l j)).bounded)
      (fun j => by
        induction j using Fin.cases with
        | zero => exact hXd
        | succ j => exact (hY (l j)).depends)
    simp only [Fin.prod_univ_succ,y,F,Fin.cons_zero,Fin.cons_succ] at hb'
    refine hb'.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC₂₀.le
      (Detect.prediction_nonneg _ _)))
    refine (Finset.prod_le_prod₀ (fun j _ => mul_nonneg hC₂₀.le (Detect.prediction_nonneg _ _))
      fun j _ => mul_le_mul_of_nonneg_left (hY (l j)).prediction hC₂₀.le).trans_eq ?_
    simp
  let m := (probeUnit ν S p (reciprocal R hR)).val
  have hexp (σ) : m^n * Heat.cosine (charge s x) σ =
      ∑ l : Fin n → Fin 2, coefficient s l * ∏ j, spin ν S p R hR (l j) (moveSpin (x j) σ) := by
    have he := Heat.Sign.expand s x σ
    change m^n * XY.re (charge s x (fun z => XY.point (σ z))) = _
    rw [he,Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [spin,moveSpin,add_zero,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin]
    ring
  have hint (l : Fin n → Fin 2) : Integrable (fun σ => X (moveSpin b σ) *
      ∏ j, spin ν S p R hR (l j) (moveSpin (x j) σ)) μ.toMeasure := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (.of_compactSpace _)
    refine (hXc.comp (continuous_shift b)).mul (continuous_finsetProd _ fun j _ => ?_)
    exact (hY (l j)).continuous.comp (continuous_shift _)
  have hpair : paired ν S p μ R hR s x X b = (Unit.p ν R)⁻¹ * ∑ l : Fin n → Fin 2,
      coefficient s l * ∫ σ, X (moveSpin b σ) *
        ∏ j, spin ν S p R hR (l j) (moveSpin (x j) σ) ∂μ.toMeasure := by
    have he : (fun σ => m^n * (X (moveSpin b σ) * Heat.cosine (charge s x) σ)) = fun σ =>
        ∑ l : Fin n → Fin 2, coefficient s l * (X (moveSpin b σ) *
          ∏ j, spin ν S p R hR (l j) (moveSpin (x j) σ)) := by
      funext σ
      rw [mul_left_comm,hexp,Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => mul_left_comm _ _ _
    rw [paired,mul_comm (_^n),mul_assoc,← integral_const_mul]
    change _ * ∫ σ, m^n * (X (moveSpin b σ) * Heat.cosine (charge s x) σ) ∂μ.toMeasure = _
    rw [he,integral_finsetSum _ fun l _ => (hint l).const_mul _]
    simp only [integral_const_mul]
  have hsum : |∑ l : Fin n → Fin 2, coefficient s l * ∫ σ, X (moveSpin b σ) *
      ∏ j, spin ν S p R hR (l j) (moveSpin (x j) σ) ∂μ.toMeasure| ≤
        2^n * ((C₂ * prediction β X r) * (C₂*A)^n) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hn₀ : 0 ≤ (C₂ * prediction β X r) * (C₂*A)^n :=
      mul_nonneg (mul_nonneg hC₂₀.le (Detect.prediction_nonneg _ _)) (by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Heat.Sign.cost s) hn₀)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hword l) (abs_nonneg _)
  rw [hpair,abs_mul,abs_of_pos (inv_pos.mpr hP),← mul_assoc,mul_comm (_^K),mul_assoc,
    inv_mul_le_iff₀ hP]
  calc
    _ ≤ (r:ℝ)^K * (2^n * ((C₂ * prediction β X r) * (C₂*A)^n)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2^n * (C₂ * (C₂*A)^n) * ((r:ℝ)^K * prediction β X r) := by ring
    _ ≤ 2^n * (C₂ * (C₂*A)^n) * (C * Unit.p ν R) := mul_le_mul_of_nonneg_left hpred (by positivity)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference
