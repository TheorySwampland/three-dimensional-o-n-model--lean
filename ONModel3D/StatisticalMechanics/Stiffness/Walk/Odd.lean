module

public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Transfer
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Law
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! An odd local function of the signs has a mean which is paid by the mean signs at
its sites. A change of one amplitude therefore leaves the mean signs positive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open Filter MeasureTheory Function
open Color
open Directional (adjacent)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open scoped Classical Topology

variable {β : ℝ} {a : Site → ℝ} {x y : Site} {t : ℝ} {Λ S : Finset Site}
  {F G : (Site → Bool) → ℝ}

theorem sign_not (b : Bool) : sign (!b) = -sign b := by cases b <;> simp [sign]

/-- The opposite signs. -/
def opposite (ω : Site → Bool) (x : Site) : Bool := !ω x

theorem continuous_opposite : Continuous opposite :=
  continuous_pi fun x => (continuous_of_discreteTopology (f := not)).comp (continuous_apply x)

theorem sample_opposite (Λ : Finset Site) (J : Site × Fin 3 → ℝ) (F : (Site → Bool) → ℝ) :
    Frozen.sample Λ J 0 (fun _ => false) F =
      Frozen.plus Λ J 0 fun ω => F (opposite ω) := by
  have hm (b : ↥Λ → Bool) : Frozen.merge (fun _ => false) (fun i => !b i) =
      opposite (Frozen.merge (fun _ => true) b) := by
    funext x
    by_cases hx : x ∈ Λ <;> simp [Frozen.merge, opposite, hx]
  have he (ω : Site → Bool) : Frozen.energy Λ J 0 (opposite ω) = Frozen.energy Λ J 0 ω := by
    simp only [Frozen.energy, opposite, sign_not, neg_mul_neg, Pi.zero_apply, zero_mul]
  have hs (f : (↥Λ → Bool) → ℝ) : ∑ b, f b = ∑ b : ↥Λ → Bool, f fun i => !b i :=
    (Fintype.sum_equiv (Equiv.piCongrRight fun _ : ↥Λ => Equiv.boolNot)
      (fun b => f fun i => !b i) f fun _ => rfl).symm
  have hp : Frozen.partition Λ J 0 (fun _ => false) = Frozen.partition Λ J 0 fun _ => true := by
    rw [Frozen.partition, hs]
    simp only [hm, he]
    rfl
  rw [Frozen.plus, Frozen.sample, Frozen.sample, Frozen.average, Frozen.average, hs]
  simp only [hm, Frozen.chance, he, hp]

/-- Positive exterior signs favour increasing functions. -/
theorem integral_opposite_le (hβ : 0 ≤ β) (ha : ∀ x, 0 ≤ a x) (hF : Continuous F)
    (hm : Monotone F) : ∫ ω, F (opposite ω) ∂(Frozen.law β 0 a).toMeasure ≤
      ∫ ω, F ω ∂(Frozen.law β 0 a).toMeasure := by
  have hJ := Frozen.bond_nonneg hβ ha
  refine le_of_tendsto_of_tendsto' (Frozen.tendsto_plus hJ (Frozen.site 0 a)
    (hF.comp continuous_opposite)) (Frozen.tendsto_plus hJ (Frozen.site 0 a) hF) fun Λ => ?_
  rw [Stem.site_zero]
  exact (sample_opposite Λ _ F).symm.trans_le
    (Frozen.sample_mono hJ Λ 0 (fun _ => Bool.false_le _) hm)

theorem sign_le_sign {b c : Bool} (h : b ≤ c) : sign b ≤ sign c := by
  cases b <;> cases c
  · exact le_rfl
  · norm_num [sign]
  · exact absurd h (by decide)
  · exact le_rfl

/-- The mean of an odd function is paid by the mean signs. -/
theorem integral_odd_le (hβ : 0 ≤ β) (ha : ∀ x, 0 ≤ a x) (hG : Continuous G)
    (ho : ∀ ω, G (opposite ω) = -G ω) (hS : ∀ ω ζ, (∀ x ∈ S, ω x = ζ x) → G ω = G ζ) {K : ℝ}
    (hK : ∀ ω, |G ω| ≤ K) :
    ∫ ω, G ω ∂(Frozen.law β 0 a).toMeasure ≤ K * ∑ x ∈ S, magnet β 0 a x := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK fun _ => true)
  let F (ω : Site → Bool) := K * ∑ x ∈ S, sign (ω x) - G ω
  have hs : Continuous fun ω : Site → Bool => K * ∑ x ∈ S, sign (ω x) :=
    continuous_const.mul (continuous_finsetSum _ fun x _ => Frozen.continuous_sign x)
  have hF : Continuous F := hs.sub hG
  have hm : Monotone F := by
    intro ω ζ h
    by_cases he : ∀ x ∈ S, ω x = ζ x
    · have h1 : ∑ x ∈ S, sign (ω x) = ∑ x ∈ S, sign (ζ x) :=
        Finset.sum_congr rfl fun x hx => congrArg sign (he x hx)
      simp only [F, h1, hS ω ζ he, le_refl]
    · push Not at he
      obtain ⟨z, hz, hne⟩ := he
      have h2 : sign (ω z) + 2 ≤ sign (ζ z) := by
        have h3 := h z
        rcases hb : ω z with _ | _ <;> rcases hc : ζ z with _ | _
        · exact absurd (hb.trans hc.symm) hne
        · norm_num [sign]
        · rw [hb, hc] at h3
          exact absurd (le_antisymm h3 (Bool.false_le _)) (by simp)
        · exact absurd (hb.trans hc.symm) hne
      have h3 : ∑ x ∈ S, sign (ω x) + 2 ≤ ∑ x ∈ S, sign (ζ x) := by
        rw [← Finset.add_sum_erase S _ hz, ← Finset.add_sum_erase S (fun x => sign (ζ x)) hz]
        have h4 := Finset.sum_le_sum fun x (_ : x ∈ S.erase z) => sign_le_sign (h x)
        linarith
      have h4 := mul_le_mul_of_nonneg_left h3 hK0
      have h5 := abs_le.mp (hK ω)
      have h6 := abs_le.mp (hK ζ)
      simp only [F]
      linarith
  have h1 := integral_opposite_le hβ ha hF hm
  have h2 (ω : Site → Bool) : F (opposite ω) = -F ω := by
    simp only [F, ho, opposite, sign_not, Finset.sum_neg_distrib]
    ring
  simp only [h2, integral_neg] at h1
  have h3 : ∫ ω, F ω ∂(Frozen.law β 0 a).toMeasure =
      K * ∑ x ∈ S, magnet β 0 a x - ∫ ω, G ω ∂(Frozen.law β 0 a).toMeasure := by
    rw [integral_sub (integrable_law β 0 a hs) (integrable_law β 0 a hG), integral_const_mul,
      integral_finsetSum _ fun x _ => integrable_law β 0 a (Frozen.continuous_sign x)]
    rfl
  linarith

/-- A smaller positive amplitude at one site leaves all mean signs positive. -/
theorem magnet_update_pos (hβ : 0 < β) (ha : Stem.IsInner a) (hm : 0 < magnet β 0 a x)
    (ht : t ∈ Set.Ioc 0 (a x)) (y : Site) : 0 < magnet β 0 (update a x t) y := by
  have hb : Stem.IsInner (update a x t) := fun z => by
    by_cases h : z = x
    · subst h
      rw [update_self]
      exact ⟨ht.1, ht.2.trans (ha z).2⟩
    · rw [update_of_ne h]
      exact ha z
  let c := a x - update a x t x
  let G (ω : Site → Bool) := sign (ω x) * Real.exp (c * torque β 0 (update a x t) x ω)
  have hT := continuous_torque β 0 (update a x t) x
  have hG : Continuous G :=
    (Frozen.continuous_sign x).mul (Real.continuous_exp.comp (continuous_const.mul hT))
  have hodd (ω : Site → Bool) : torque β 0 (update a x t) x (opposite ω) =
      torque β 0 (update a x t) x ω := by
    simp only [torque, opposite, sign_not, mul_neg, Finset.sum_neg_distrib]
    ring
  have h1 := integral_update hβ.le hb.nonneg 0 x (ha x).1.le (Frozen.continuous_sign x)
  rw [update_idem, update_eq_self] at h1
  have hpos : 0 < ∫ ω, G ω ∂(Frozen.law β 0 (update a x t)).toMeasure := by
    by_contra hn
    have h2 : magnet β 0 a x ≤ 0 := h1.trans_le (div_nonpos_of_nonpos_of_nonneg (not_lt.mp hn)
      (integral_nonneg fun ω => (Real.exp_pos _).le))
    exact absurd hm (not_lt.mpr h2)
  have h2 := integral_odd_le (S := insert x (adjacent x))
    (K := Real.exp (|c| * (0 + β * ∑ z ∈ adjacent x, update a x t z))) hβ.le hb.nonneg hG
    (fun ω => by simp only [G, hodd, opposite, sign_not, neg_mul]) (fun ω ζ h => by
      have h3 : ω x = ζ x := h x (Finset.mem_insert_self _ _)
      have h4 : ∑ z ∈ adjacent x, update a x t z * sign (ω z) =
          ∑ z ∈ adjacent x, update a x t z * sign (ζ z) :=
        Finset.sum_congr rfl fun z hz => by rw [h z (Finset.mem_insert_of_mem hz)]
      simp only [G, torque, h3, h4]) (fun ω => by
      rw [abs_mul, Frozen.sign_abs, one_mul, Real.abs_exp]
      refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_torque_le hβ.le le_rfl hb.nonneg x ω) (abs_nonneg _))
  have h3 := (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp (hpos.trans_le h2)
  obtain ⟨z, _, hz⟩ := Finset.exists_lt_of_sum_lt (by simpa using h3 :
    ∑ z ∈ insert x (adjacent x), (0:ℝ) < ∑ z ∈ insert x (adjacent x), magnet β 0 (update a x t) z)
  exact Stem.magnet_pos hβ hb hz y

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
