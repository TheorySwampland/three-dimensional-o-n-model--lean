module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Peripheral
import Mathlib.RingTheory.MvPowerSeries.Order

/-! Coefficientwise Gibbs weights from genuine rapid potentials with all finite moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MvPowerSeries
open scoped Nat

variable {ι : Type*} [DecidableEq ι] (e : Estimates hk)
    (h k : (ι →₀ ℕ) → regular hk)

def generator : MvPowerSeries ι (Module.End ℝ (regular hk)) :=
  fun d => multiply (h d)

def jet (m : ℕ) : MvPowerSeries ι (Module.End ℝ (regular hk)) :=
  ∑ n ∈ range (m+1), ((n.factorial:ℝ)⁻¹) • (generator h)^n

omit [DecidableEq ι] in
theorem const_generator (h0 : h 0 = 0) : constantCoeff (generator h) = 0 := by
  change multiply (h 0) = _
  rw [h0]
  exact LinearMap.ext fun x => (times_comm _ _).trans (map_zero (multiply x))

omit [DecidableEq ι] in
theorem jet_zero : jet h 0 = 1 := by simp [jet]

/-- The actual finite exponential weight. Each coefficient only uses finitely many powers. -/
def boltzmann (_h0 : h 0 = 0) : Density ι e where
  entry d := coeff d (jet h d.degree) ⟨_,regular_one e⟩
  initial := by
    rw [map_zero,jet_zero,coeff_zero_eq_constantCoeff_apply,map_one]
    rfl

theorem generator_commute : Commute (generator h) (generator k) := by
  apply MvPowerSeries.ext
  intro d
  rw [coeff_mul,coeff_mul,Finsupp.sum_antidiagonal_swap d
    (fun i j => coeff i (generator k) * coeff j (generator h))]
  refine sum_congr rfl fun a _ => LinearMap.ext fun x => ?_
  change times (h a.1) (times (k a.2) x) = times (k a.2) (times (h a.1) x)
  rw [← times_assoc,times_comm (h a.1),times_assoc]

omit [DecidableEq ι] in
theorem generator_add : generator (h+k) = generator h + generator k := by
  apply MvPowerSeries.ext
  intro d
  rw [map_add]
  apply LinearMap.ext
  intro f
  change times (h d + k d) f = times (h d) f + times (k d) f
  rw [times_comm]
  exact (map_add (multiply f) _ _).trans (congrArg₂ (· + ·) (times_comm _ _) (times_comm _ _))

variable {m : ℕ}

theorem Prefix.pow {a b : MvPowerSeries ι (Module.End ℝ (regular hk))}
    (ha : Prefix m a b) (n : ℕ) : Prefix m (a^n) (b^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact fun _ _ => rfl
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul ha

theorem boltzmann_prefix (h0 : h 0 = 0) (k0 : k 0 = 0)
    (he : ∀ d : ι →₀ ℕ, d.degree ≤ m → h d = k d) :
    ∀ d : ι →₀ ℕ, d.degree ≤ m →
      (boltzmann e h h0).entry d = (boltzmann e k k0).entry d := by
  have ht : Prefix m (generator h) (generator k) := fun d hd => congrArg multiply (he d hd)
  intro d hd
  apply congrArg (fun L : Module.End ℝ (regular hk) => L ⟨_,regular_one e⟩)
  change coeff d (jet h d.degree) = coeff d (jet k d.degree)
  simp only [jet,map_sum]
  exact sum_congr rfl fun n _ => by
    rw [show coeff d ((n.factorial:ℝ)⁻¹ • generator h ^ n) =
      (n.factorial:ℝ)⁻¹ • coeff d (generator h ^ n) from rfl,(ht.pow n) d hd]
    rfl

theorem boltzmann_zero : (boltzmann (ι := ι) e 0 rfl).operator = 1 := by
  have hz : generator (hk := hk) (0 : (ι →₀ ℕ) → regular hk) = 0 := by
    apply MvPowerSeries.ext
    intro d
    rw [map_zero]
    exact LinearMap.ext fun x => (times_comm _ _).trans (map_zero (multiply x))
  apply MvPowerSeries.ext
  intro d
  have he : jet (hk := hk) (0 : (ι →₀ ℕ) → regular hk) d.degree = 1 := by
    rw [jet,hz,sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
    · simp
    intro n _ hn
    rw [zero_pow hn,smul_zero]
  change multiply (coeff d (jet _ _) ⟨_,regular_one e⟩) = _
  rw [he,coeff_one]
  split
  · exact multiply_one e
  exact LinearMap.ext fun x => (times_comm _ _).trans (map_zero (multiply x))


omit [DecidableEq ι] in
theorem across {I J : Type*} (S : Finset I) (P : (J → regular hk) → Prop)
    (ha : ∀ f g, P f → P g → P (f+g)) (hz : P 0)
    (v : I → J → regular hk) (hv : ∀ i ∈ S, P (v i)) : P (fun n => ∑ i ∈ S, v i n) := by
  rw [show (fun n => ∑ i ∈ S, v i n) = ∑ i ∈ S, v i from by ext j; simp]
  exact sum_induction _ _ ha hz hv

theorem boltzmann_induction {J : Type*} (h : J → (ι →₀ ℕ) → regular hk)
    (h0 : ∀ n, h n 0 = 0) (P : (ι →₀ ℕ) → (J → regular hk) → Prop)
    (hp : P 0 (fun _ => ⟨_,regular_one e⟩)) (hz : ∀ d, P d 0)
    (ha : ∀ d f g, P d f → P d g → P d (f + g))
    (hm : ∀ a b f g, P a f → P b g → P (a+b) (fun n => times (f n) (g n)))
    (hs : ∀ d (c : ℝ) f, P d f → P d (c • f))
    (hh : ∀ d, P d (fun n => h n d)) :
    ∀ d, P d (fun n => (boltzmann e (h n) (h0 n)).entry d) := by
  let oneTest : regular hk := ⟨_,regular_one e⟩
  have hpow (r : ℕ) (d : ι →₀ ℕ) : P d (fun n => coeff d (generator (h n)^r) oneTest) := by
    induction r generalizing d with
    | zero =>
      simp only [pow_zero,coeff_one]
      by_cases hd : d = 0
      · subst d; exact hp
      simp only [ite_eq_right hd]; exact hz d
    | succ r ih =>
      simp only [pow_succ',coeff_mul,LinearMap.sum_apply,mul_apply_eq_comp]
      refine across (antidiagonal d) (P d) (ha d) (hz d) (fun a : (ι →₀ ℕ) × (ι →₀ ℕ) => fun n => multiply (h n a.1)
        ((coeff a.2 (generator (h n)^r)) oneTest)) ?_
      intro a ha
      exact (mem_antidiagonal.mp ha) ▸ hm a.1 a.2 _ _ (hh a.1) (ih a.2)
  intro d
  change P d (fun n => coeff d (jet (h n) d.degree) oneTest)
  simp only [jet,map_sum,LinearMap.sum_apply]
  exact across (range (d.degree+1)) (P d) (ha d) (hz d) (fun (k : ℕ) n => ((k.factorial:ℝ)⁻¹) •
    (coeff d (generator (h n)^k)) oneTest) fun k _ => hs d ((k.factorial:ℝ)⁻¹) _ (hpow k d)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
