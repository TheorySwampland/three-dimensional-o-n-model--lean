module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Close
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Flow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Cap
import NonzeroQFT.AngularVolume

/-! Integrate the near bound over the configurations with a spectator close to
the pair. Any slot can be the close one. The total power is three minus twice
the exponent of the norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Stress.Geometry
open MeasureTheory Metric
open scoped ENNReal
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B h t q : ℝ} {v p : Point 2} {n : ℕ}
  {L : Set (Point 2)}

/-- Some spectator is closer than t times the width. -/
def closeSet (t h : ℝ) (p : Point 2) : Set (Config 2 n) := {y | ∃ i, radius (y i - p) < t * h}

theorem ae_injective_ends (hh : 0 < h) (hv : radius v = 1) (p : Point 2) (n : ℕ) :
    ∀ᵐ y : Config 2 n, Function.Injective (ends h v p y) := by
  have ha (e : Point 2) (i : Fin n) : ∀ᵐ y : Config 2 n, y i ≠ e :=
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure (Point 2))) i).ae
      (Measure.ae_ne volume e)
  have hn : p - h • v ≠ p + h • v := by
    intro he
    refine smul_ne_zero hh.ne' (axis_ne hv) (self_eq_neg.mp ?_)
    have hs := congrArg (fun w => w - p) he
    simpa using hs.symm
  filter_upwards [ae_injective_config n, ae_all_iff.mpr (ha (p - h • v)),
    ae_all_iff.mpr (ha (p + h • v))] with y hy h₁ h₂
  refine Fin.cons_injective_iff.mpr ⟨?_, Fin.cons_injective_iff.mpr ⟨?_, hy⟩⟩
  · rintro ⟨i, hi⟩
    revert hi
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero]
      exact fun he => hn he.symm
    · rw [Fin.cons_succ]
      exact h₁ j
  · rintro ⟨j, hj⟩
    exact h₂ j hj

theorem RowBound.mono {g k s : Point 2 → ℝ≥0∞} {ρ : Measure (Point 2)} {A D : ℝ≥0∞}
    (hb : RowBound g k s ρ A) (hA : A ≤ D) : RowBound g k s ρ D :=
  ⟨hb.fixed.trans hA, fun w => (hb.later w).trans hA, hb.marked.trans hA,
    fun w => (hb.moved w).trans (mul_le_mul_left hA _)⟩

private theorem strength_power (hq : 0 ≤ q) (Δ B : ℝ) (hh : 0 < h) :
    ENNReal.ofReal |strength Δ B h| ^ q =
      ENNReal.ofReal |strength Δ B 1| ^ q * ENNReal.ofReal (h ^ (q * (2 * Δ - 2))) := by
  have hp := Real.rpow_nonneg hh.le (2 * Δ - 2)
  have hs := strength_mul Δ B hh one_pos
  rw [mul_one] at hs
  rw [hs, abs_mul, abs_of_nonneg hp, mul_comm, ENNReal.ofReal_mul (abs_nonneg _),
    ENNReal.mul_rpow_of_nonneg _ _ hq, ENNReal.ofReal_rpow_of_nonneg hp hq,
    ← Real.rpow_mul hh.le, mul_comm (2 * Δ - 2) q]

private theorem slot_integral {b : ℝ} {A D : ℝ≥0∞} {u w : Point 2} (i : Fin n)
    (hL : volume L ≠ ⊤)
    (h₁ : RowBound (endWeight b u w) (pole b) (fun _ => 0) (volume.restrict L) A)
    (h₂ : RowBound (endWeight b u w) (pole b) (fun _ => 0)
      (volume.restrict (closedBall p (t * h))) (A * D)) :
    ∫⁻ y in Set.univ.pi (Function.update (fun _ : Fin n => L) i (closedBall p (t * h))),
      chain (endWeight b u w) (pole b) y ≤ (2 * (n + 1) * A) ^ n * D := by
  let Y := Function.update (fun _ : Fin n => L) i (closedBall p (t * h))
  let ρ (j : Fin n) := (volume : Measure (Point 2)).restrict (Y j)
  have hY (j : Fin n) : volume (Y j) ≠ ⊤ := by
    by_cases hj : j = i
    · subst hj
      simpa only [Y, Function.update_self] using measure_closedBall_lt_top.ne
    · simpa only [Y, Function.update_of_ne hj] using hL
  have : ∀ j, IsFiniteMeasure (ρ j) := fun j => isFiniteMeasure_restrict.mpr (hY j)
  have he : (volume : Measure (Config 2 n)).restrict (Set.univ.pi Y) = Measure.pi ρ :=
    Measure.restrict_pi_pi (fun _ : Fin n => (volume : Measure (Point 2))) Y
  have hb (j : Fin n) : RowBound (endWeight b u w) (pole b) (fun _ => 0) (ρ j)
      (A * if j = i then D else 1) := by
    by_cases hj : j = i
    · subst hj
      simpa only [ρ, Y, Function.update_self, ite_true] using h₂
    · simpa only [ρ, Y, Function.update_of_ne hj, hj, ite_false, mul_one] using h₁
  have hc := chain_lintegral (measurable_endWeight b u w) (measurable_pole b)
    measurable_const le_rfl ρ _ hb
  rw [he]
  refine (le_of_eq ?_).trans (hc.trans_eq ?_)
  · refine lintegral_congr fun y => ?_
    simp [marks]
  · simp only [← mul_assoc]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i)]

/-- The close region has a positive gain whenever the exponent is below 3/2. -/
theorem close_integral (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ) (hv : radius v = 1)
    (hq : 1 ≤ q) (hq' : q * (2 * Δ) < 3) (ht : 0 ≤ t) (hL : volume L ≠ ⊤) (n : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ (p : Point 2) (l : Fin n → Fin 2),
      ∫⁻ y in Set.univ.pi (fun _ : Fin n => L) ∩ closeSet t h p,
        ‖pair K Δ B h v p l y‖ₑ ^ q ≤ C * ENNReal.ofReal (h ^ (3 - 2 * q)) := by
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hΔ : 0 < Δ := one_half_pos.trans hl.lower
  have hb : 0 < q * (2 * Δ) := by positivity
  obtain ⟨A₀, hA₀, hrow⟩ := fixed_row hb hq' hL
  let A := A₀ + 3 * ENNReal.ofReal (ballCost (q * (2 * Δ)) t)
  have hA : A ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨hA₀, ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top⟩
  let E := ENNReal.ofReal |strength Δ B 1| ^ q * nearFactor q n
  let F := (2 * (n + 1) * A) ^ n
  have hE : E ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hq₀.le ENNReal.ofReal_ne_top) (nearFactor_ne_top hq n)
  have hF : F ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    ENNReal.ofNat_ne_top (ENNReal.add_ne_top.mpr
      ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)) hA)
  refine ⟨n * (E * F), ENNReal.mul_ne_top (ENNReal.natCast_ne_top n)
    (ENNReal.mul_ne_top hE hF), fun h hh h1 p l => ?_⟩
  let u := p - h • v
  let w := p + h • v
  let D := ENNReal.ofReal (h ^ (3 - q * (2 * Δ)))
  have hslot (i : Fin n) :
      ∫⁻ y in Set.univ.pi (Function.update (fun _ : Fin n => L) i (closedBall p (t * h))),
        ‖pair K Δ B h v p l y‖ₑ ^ q ≤ E * F * ENNReal.ofReal (h ^ (3 - 2 * q)) := by
    have hs := slot_integral (n := n) (t := t) (h := h) (p := p) (D := D) i hL
      ((hrow u w).mono (le_self_add : A₀ ≤ A))
      ((ball_row hb hq' hh h1 ht p u w).mono (by
        rw [← mul_assoc]
        exact mul_le_mul_left le_add_self _))
    have hm := measurable_chain (n := n) (measurable_endWeight (q * (2 * Δ)) u w)
      (measurable_pole (q * (2 * Δ)))
    have hd : ENNReal.ofReal (h ^ (q * (2 * Δ - 2))) * D =
        ENNReal.ofReal (h ^ (3 - 2 * q)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hh.le _), ← Real.rpow_add hh]
      congr 2
      ring
    calc
      _ ≤ ∫⁻ y in Set.univ.pi (Function.update (fun _ : Fin n => L) i (closedBall p (t * h))),
          ENNReal.ofReal |strength Δ B h| ^ q * nearFactor q n *
            chain (endWeight (q * (2 * Δ)) u w) (pole (q * (2 * Δ))) y :=
        lintegral_mono_ae (ae_restrict_of_ae ((ae_injective_ends hh hv p n).mono fun y hy =>
          pair_chain hν hS hl B hq l y hy))
      _ ≤ ENNReal.ofReal |strength Δ B h| ^ q * nearFactor q n * (F * D) := by
        rw [lintegral_const_mul _ hm]
        exact mul_le_mul_right hs _
      _ = E * F * (ENNReal.ofReal (h ^ (q * (2 * Δ - 2))) * D) := by
        rw [strength_power hq₀.le Δ B hh]
        ring
      _ = _ := by rw [hd]
  have hsub : Set.univ.pi (fun _ : Fin n => L) ∩ closeSet t h p ⊆
      ⋃ i, Set.univ.pi (Function.update (fun _ : Fin n => L) i (closedBall p (t * h))) := by
    rintro y ⟨hy, i, hi⟩
    refine Set.mem_iUnion.mpr ⟨i, fun j _ => ?_⟩
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, mem_closedBall, dist_eq_norm]
      exact (radius_ge _).trans hi.le
    · rw [Function.update_of_ne hj]
      exact hy j (Set.mem_univ j)
  refine (lintegral_mono_set hsub).trans ((lintegral_iUnion_le _ _).trans ?_)
  rw [tsum_fintype]
  refine (Finset.sum_le_sum fun i _ => hslot i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Away from the close region the marked majorant is independent of the width. -/
theorem far_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : IsConformalScalingLimit ν S z μ M W K Δ) {G : Mixed} (hs : HasPairLimit K G Δ B)
    (hv : radius v = 1) (hq : 0 ≤ q) (n : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ t : ℝ, 0 < t ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ h : ℝ, 0 < h → h < ε →
      ∀ (p : Point 2) (l : Fin n → Fin 2) (y : Config 2 n),
        Function.Injective (Fin.cons p y : Config 2 (n + 1)) → y ∉ closeSet t h p →
          ‖pair K Δ B h v p l y‖ₑ ^ q ≤ C * envelope Δ q p y := by
  obtain ⟨C, hC, δ, hδ, hu⟩ := pair_ordered hν hS hl hv n (profile_limit hs hv)
  refine ⟨ENNReal.ofReal C ^ q * 4 ^ q, ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hq ENNReal.ofReal_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg hq ENNReal.ofNat_ne_top), 4 / δ, by positivity, δ, hδ,
    fun h hh hh' p l y hi hy => ?_⟩
  obtain ⟨hp, hy₀⟩ := Fin.cons_injective_iff.mp hi
  have hy' (i : Fin n) : y i ≠ p := fun he => hp ⟨i, he⟩
  obtain ⟨r, hr, hd, he⟩ := nearest_scale p y hy'
  refine enorm_envelope hq hC.le hy' he (hu r hr h hh ?_ p l y hy₀ hd)
  rcases he with rfl | ⟨i, rfl⟩
  · rwa [one_mul]
  · have hc : 4 / δ * h ≤ radius (y i - p) := not_lt.mp fun hlt => hy ⟨i, hlt⟩
    have hρ : 0 < radius (y i - p) := (by positivity : 0 < 4 / δ * h).trans_le hc
    rw [div_mul_eq_mul_div, div_lt_iff₀ hρ]
    have hx : 4 * h ≤ δ * radius (y i - p) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hδ] at hc
      linarith
    linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion
end
