module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Close
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The energy of the marked potential at the scale R is at most a constant times R, for
all powers of the potential of a nonnegative source and for the potential of every
bounded source, continuity/scalar-variance/potential.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory Function Set Filter ProbabilityTheory
open Color hiding climb rise excess
open Mark (Axes)
open Directional (adjacent)
open Retain (HasRetainedSet)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Classical Topology ENNReal

variable {N : ℕ+} {β t p R : ℝ} {E : Axes N} {x y z : Site} {n : ℕ}
  {Q : Finset Site} {g : Site → ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem weighed_one_le (hβ : 0 ≤ β) (R : ℝ) (x : Site) :
    weighed β R E ν Q g 1 x ≤ weighed β R E ν Q g 2 x + 1 := by
  have hm : Measurable fun η => ENNReal.ofReal (speed β E x η) *
      ENNReal.ofReal (pot β R E Q g x η ^ 2) := (measurable_speed hβ E x).ennreal_ofReal.mul
    ((measurable_pot hβ R E Q g x).pow_const 2).ennreal_ofReal
  refine le_trans (lintegral_mono fun η => ?_) (le_of_eq ((lintegral_add_left hm fun _ => 1).trans
    (by rw [lintegral_const, measure_univ, mul_one]; rfl)))
  have h1 : pot β R E Q g x η ^ 1 ≤ pot β R E Q g x η ^ 2 + 1 := by
    nlinarith [sq_nonneg (pot β R E Q g x η - 1), sq_nonneg (pot β R E Q g x η + 1)]
  refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal h1) _).trans ?_
  rw [ENNReal.ofReal_add (sq_nonneg _) zero_le_one, ENNReal.ofReal_one, mul_add, mul_one]
  exact add_le_add le_rfl (ENNReal.ofReal_le_one.mpr (speed_le_one β E x η hβ))

theorem heap_one_le (hβ : 0 ≤ β) (R : ℝ) (n : ℕ) :
    heap β R E ν Q g 1 n ≤ heap β R E ν Q g 2 n + (box n).card := by
  refine iSup_le fun z => (Finset.sum_le_sum fun x _ => weighed_one_le hβ R x).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    show (move z (box n)).card = (box n).card from Finset.card_map _]
  exact add_le_add (le_iSup (fun z => ∑ x ∈ move z (box n), weighed β R E ν Q g 2 x) z) le_rfl

/-- The source of a power between two given ones. -/
theorem fuel_le_add (hβ : 0 ≤ β) (R : ℝ) (hg : ∀ x, 0 ≤ g x) (hp : 2 ≤ p) {a : ℕ} (ha : p ≤ a) :
    fuel β R E ν Q g p ≤ ENNReal.ofReal p * (fuel β R E ν Q g (((1:ℕ):ℝ) + 1/2) +
      fuel β R E ν Q g ((a:ℝ) + 1/2)) := by
  have hu0 := pot_nonneg (Q := Q) hβ hg R E
  have hs0 := push_nonneg β R E Q g
  have ha2 : 2 ≤ (a:ℝ) := hp.trans ha
  have hf (e : ℝ) (he : 0 ≤ e) (x : Site) (η : SpinConfiguration N) :
      0 ≤ speed β E x η * push β R E Q g x η * pot β R E Q g x η ^ e :=
    mul_nonneg (mul_nonneg (speed_nonneg hβ E x η) (hs0 x η)) (Real.rpow_nonneg (hu0 x η) e)
  have hm (e : ℝ) (x : Site) : Measurable fun η => ENNReal.ofReal (e * (speed β E x η *
      push β R E Q g x η * pot β R E Q g x η ^ (e - 1))) :=
    ((((measurable_speed hβ E x).mul (measurable_push hβ R E Q g x)).mul
      ((measurable_pot hβ R E Q g x).pow_const _)).const_mul e).ennreal_ofReal
  rw [fuel, fuel, fuel, ← tsum_add, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun x => ?_
  dsimp only
  rw [← lintegral_add_left (hm _ x), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun η => ?_
  have h1 := hf (((1:ℕ):ℝ) + 1/2 - 1) (by norm_num) x η
  have h2 := hf ((a:ℝ) + 1/2 - 1) (by linarith) x η
  dsimp only
  rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) h1) (mul_nonneg (by positivity) h2),
    ← ENNReal.ofReal_mul (by linarith)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by linarith))
  have h3 : pot β R E Q g x η ^ (p - 1) ≤ pot β R E Q g x η ^ (((1:ℕ):ℝ) + 1/2 - 1) +
      pot β R E Q g x η ^ ((a:ℝ) + 1/2 - 1) := by
    have hu := hu0 x η
    rcases le_total (pot β R E Q g x η) 1 with h | h
    · refine le_trans ?_ (le_add_of_nonneg_right (Real.rpow_nonneg hu _))
      rcases hu.eq_or_lt with h0 | h0
      · rw [← h0, Real.zero_rpow (by linarith), Real.zero_rpow (by norm_num)]
      · exact Real.rpow_le_rpow_of_exponent_ge h0 h (by push_cast; linarith)
    · exact le_trans (Real.rpow_le_rpow_of_exponent_le h (by linarith))
        (le_add_of_nonneg_left (Real.rpow_nonneg hu _))
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (speed_nonneg hβ E x η) (hs0 x η))
  rw [mul_add] at h4
  refine h4.trans (add_le_add (le_mul_of_one_le_left h1 (by norm_num))
    (le_mul_of_one_le_left h2 (by linarith)))

/-- The source of a power of the potential weighs at most a constant times the scale. -/
theorem exists_fuel_scale (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν)
    (ht : HasRetainedSet β E ν t) (L : ℕ) (hp : 2 ≤ p) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (R : ℕ) (Q : Finset Site) (g : Site → ℝ), 1 ≤ R → Q ⊆ box (L * R) →
        (∀ y, g y ∈ Icc (0:ℝ) 1) → fuel β R E ν Q g p ≤ ENNReal.ofReal (C * R) := by
  obtain ⟨a, hpa⟩ := exists_nat_ge p
  have ha2 : 2 ≤ a := by exact_mod_cast hp.trans hpa
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  obtain ⟨F₁, hF₁, h₁⟩ := exists_fuel_le (E := E) hβ hν ha (a := 1) le_rfl
  obtain ⟨F₂, hF₂, h₂⟩ := exists_fuel_le (E := E) hβ hν ha (a := b + 1) (by omega)
  obtain ⟨M₁, hM₁, m₁⟩ := exists_heap_le hβ hν ha ht (a := 1) le_rfl (L + 1)
  obtain ⟨M₂, hM₂, m₂⟩ := exists_heap_le hβ hν ha ht (a := b) (by omega) (L + 1)
  let D := F₁ * (M₁ + 2) + F₂ * (M₂ + 1)
  have hD : 0 ≤ D := by positivity
  have hp0 : 0 < p := by linarith
  refine ⟨p * D * (27 * (L + 1) ^ 3), by positivity, fun R Q g hR hQ hg => ?_⟩
  have hR1 : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : (0:ℝ) < R := by linarith
  let n := (L + 1) * R
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hnR : (n:ℝ) ≤ (L + 1) * R := by simp only [n]; push_cast; exact le_rfl
  have hQn : Q ⊆ box n := hQ.trans (monotone_nat_of_le_succ Pressure.box_succ
    (Nat.mul_le_mul_right R L.le_succ))
  have hg0 : ∀ x, 0 ≤ g x := fun x => (hg x).1
  let B : ℝ≥0∞ := (box n).card
  have e₁ : heap β R E ν Q g 1 n + B ≤ ENNReal.ofReal (M₁ + 2) * B := by
    refine (add_le_add ((heap_one_le hβ.le R n).trans (add_le_add
      (m₁ R Q g n hR1 hn hnR hg hQn) le_rfl)) le_rfl).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add hM₁ zero_le_two, ENNReal.ofReal_ofNat]
    ring
  have e₂ : heap β R E ν Q g (b + 1) n + B ≤ ENNReal.ofReal (M₂ + 1) * B := by
    refine (add_le_add (m₂ R Q g n hR1 hn hnR hg hQn) le_rfl).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add hM₂ zero_le_one, ENNReal.ofReal_one]
    ring
  have hB : B ≤ ENNReal.ofReal (27 * (L + 1) ^ 3 * (R:ℝ) ^ 3) := by
    simp only [B]
    rw [← ENNReal.ofReal_natCast, Pressure.box_card]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    calc (2 * (n:ℝ) + 1) ^ 3 ≤ (3 * ((L + 1) * R)) ^ 3 := by
          gcongr
          linarith
      _ = _ := by ring
  refine (fuel_le_add hβ.le R hg0 hp hpa).trans ?_
  refine (mul_le_mul_right (add_le_add ((h₁ R Q g n hR0 hg hQn).trans (mul_le_mul_right e₁ _))
    ((h₂ R Q g n hR0 hg hQn).trans (mul_le_mul_right e₂ _))) _).trans ?_
  calc _ = (ENNReal.ofReal p * (ENNReal.ofReal (F₁ / R ^ 2) * ENNReal.ofReal (M₁ + 2) +
        ENNReal.ofReal (F₂ / R ^ 2) * ENNReal.ofReal (M₂ + 1))) * B := by ring
    _ = ENNReal.ofReal (p * D / R ^ 2) * B := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hp0.le]
      refine congrArg (fun q => ENNReal.ofReal q * B) ?_
      simp only [D]
      field_simp
    _ ≤ ENNReal.ofReal (p * D / R ^ 2) * ENNReal.ofReal (27 * (L + 1) ^ 3 * (R:ℝ) ^ 3) :=
      mul_le_mul_right hB _
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine congrArg ENNReal.ofReal ?_
      field_simp

/-- A function of the environment has the same mean under both laws. -/
theorem lintegral_shade (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N))
    {G : SpinConfiguration N → ℝ} (hG : Measurable G) (hc : ∀ σ, G (cover E σ) = G σ) :
    ∫⁻ η, ENNReal.ofReal (G η) ∂(shade E ν).toMeasure = ∫⁻ σ, ENNReal.ofReal (G σ) ∂ν.toMeasure := by
  rw [shade, ProbabilityMeasure.toMeasure_map, lintegral_map hG.ennreal_ofReal
    (continuous_cover E).measurable]
  simp only [hc]

theorem integral_le_of_lintegral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {G : Ω → ℝ}
    (hG : AEStronglyMeasurable G μ) (h0 : ∀ ω, 0 ≤ G ω) {c : ℝ} (hc : 0 ≤ c)
    (h : ∫⁻ ω, ENNReal.ofReal (G ω) ∂μ ≤ ENNReal.ofReal c) : Integrable G μ ∧ ∫ ω, G ω ∂μ ≤ c := by
  have hi : Integrable G μ := ⟨hG, (hasFiniteIntegral_iff_ofReal (.of_forall h0)).mpr
    (h.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, (ENNReal.ofReal_le_ofReal_iff hc).mp ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hi (.of_forall h0)]

theorem pot_cover (β R : ℝ) (E : Axes N) (Q : Finset Site) (g : Site → ℝ) (x : Site)
    (σ : SpinConfiguration N) : pot β R E Q g x (cover E σ) = pot β R E Q g x σ := by
  rw [pot, pot, amplitude_p_cover]

theorem conductance_cover (β : ℝ) (E : Axes N) (e : LatticeBond) (σ : SpinConfiguration N) :
    Retain.conductance β E (cover E σ) e = Retain.conductance β E σ e := by
  rw [Retain.conductance, Retain.conductance, amplitude_p_cover, amplitude_q_cover]

/-- The energy of the powers of the potential of a nonnegative source. -/
theorem powerEnergy (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν)
    (ht : HasRetainedSet β E ν t) : PowerEnergy β E ν := by
  intro L p hp
  obtain ⟨C, hC, hfuel⟩ := exists_fuel_scale hβ hν ha ht L hp
  refine ⟨C, fun R hR Q g hs hg F => ?_⟩
  have h := walks hβ hν ha
  have hR0 : (R:ℝ) ≠ 0 := by positivity
  have hg1 : ∀ y, g y ∈ Icc (0:ℝ) 1 := fun y => ⟨hg y, (le_abs_self _).trans (hs.bound y)⟩
  let G (e : LatticeBond) (σ : SpinConfiguration N) : ℝ := Retain.conductance β E σ e *
    (pot β R E Q g (target e) σ ^ (p / 2) - pot β R E Q g e.1 σ ^ (p / 2)) ^ 2
  have hum := measurable_pot hβ.le R E Q g
  have hGm (e : LatticeBond) : Measurable (G e) := (measurable_conductance hβ.le E e).mul
    ((((hum _).pow_const _).sub ((hum _).pow_const _)).pow_const 2)
  have hc0 (e : LatticeBond) (σ : SpinConfiguration N) : 0 ≤ Retain.conductance β E σ e := by
    rw [conductance_eq]
    exact add_nonneg (rate_nonneg hβ.le E _ _ σ) (rate_nonneg hβ.le E _ _ σ)
  have hG0 (e : LatticeBond) (σ : SpinConfiguration N) : 0 ≤ G e σ :=
    mul_nonneg (hc0 e σ) (sq_nonneg _)
  have hsum : ∫⁻ σ, ENNReal.ofReal (∑ e ∈ F, G e σ) ∂ν.toMeasure ≤ ENNReal.ofReal (C * R) := by
    rw [← lintegral_shade E ν (Finset.measurable_fun_sum _ fun e _ => hGm e) fun σ =>
      Finset.sum_congr rfl fun e _ => by simp only [G, pot_cover, conductance_cover]]
    simp only [ENNReal.ofReal_sum_of_nonneg fun e _ => hG0 e _]
    refine (lintegral_mono fun η => sum_conductance_le hβ.le E η
      (fun x => pot β R E Q g x η ^ (p / 2)) F (S := ends F) fun e he => mem_ends he).trans ?_
    exact (h.pot_energy_le hβ hp (ae_inner hβ hν ha) hR0 hg (ends F)).trans
      (hfuel R Q g hR hs.inside hg1)
  have hone (e : LatticeBond) (he : e ∈ F) : Integrable (G e) ν.toMeasure := by
    refine (integral_le_of_lintegral (c := C * R) (hGm e).aestronglyMeasurable (hG0 e)
      (by positivity) ((lintegral_mono fun σ => ENNReal.ofReal_le_ofReal ?_).trans hsum)).1
    exact Finset.single_le_sum (f := fun e => G e σ) (fun e _ => hG0 e σ) he
  have hall := (integral_le_of_lintegral (c := C * R)
    (Finset.measurable_fun_sum F fun e _ => hGm e).aestronglyMeasurable
      (fun σ => Finset.sum_nonneg fun e _ => hG0 e σ) (by positivity) hsum).2
  rw [integral_finsetSum _ hone] at hall
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun e _ => integral_congr_ae
    (.of_forall fun σ => ?_))) hall
  have hu0 := pot_nonneg (Q := Q) hβ.le hg R E
  change Retain.conductance β E σ e * (|pot β R E Q g (target e) σ| ^ (p / 2) -
    |pot β R E Q g e.1 σ| ^ (p / 2)) ^ 2 = _
  rw [abs_of_nonneg (hu0 _ σ), abs_of_nonneg (hu0 _ σ)]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
