module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Estimate.Record

/-! Uniform prices per selected label. The gain is kept as a power of the actual separation so it can also be summed for pairs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Estimate

open Finset

open MeasureTheory Position Sampling
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {B f n g W R k K : ℕ} {A : Layout B f} {ε b : ℝ} {r : Fin n → Fin B}
  {D : Finset (Tag f n)} {ξ : Tag f n → Site}
  {F : Finset (Fin f)} {S : Finset (Fin n)} {c : Fin 3}
  {l d J o m u q : ℕ} {s η P C L X Y : ℝ}

structure Budget (K o k : ℕ) (b P : ℝ) : Prop where
  one : 1 ≤ P
  coarse : (b * Insert.mass K o) *
    (b * Insert.mass K o * (Source.gain * (8*K:ℕ) * 24)^o) ≤ P
  fine : (1 + (2+b)*b) * (Source.gain * b)^k ≤ P
  shifts : 2*b ≤ P
  rows : 2*(1 + (2+b)*b) ≤ P

theorem budget (K o k : ℕ) (b : ℝ) : ∃ P, Budget K o k b P := by
  let U := (b * Insert.mass K o) * (b * Insert.mass K o * (Source.gain * (8*K:ℕ) * 24)^o)
  let V := (1 + (2+b)*b) * (Source.gain * b)^k
  exact ⟨max (max U V) (max 1 (max (2*b) (2*(1 + (2+b)*b)))),
    (le_max_left _ _).trans (le_max_right _ _),(le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _),
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem product {ι : Type} {U : Finset ι} {F : ι → ℝ}
    (hy : 0 < Y) (hP : 1 ≤ P) (hm : #U ≤ m)
    (hn : ∀ t ∈ U, 0 ≤ F t) (hp : ∀ t ∈ U, F t ≤ P * (Y⁻¹)^o) :
    ∏ t : ↥U, F t ≤ P^m * fall Y o #U := by
  refine (prod_le_prod₀ (fun (t : ↥U) _ => hn t t.2) (fun t _ => hp t t.2)).trans ?_
  rw [prod_const,card_univ,Fintype.card_coe,mul_pow,fall_eq hy]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP hm) (by positivity)

theorem mass {a : ℝ} {t : ℕ} (ha : 0 ≤ a) (hP : 1 ≤ P) (hb : 2*a ≤ P)
    (ht : 1 ≤ t) (hm : t ≤ m) : 2*a^t ≤ P^m := by
  calc
    _ ≤ (2:ℝ)^t * a^t := mul_le_mul_of_nonneg_right
      (le_self_pow₀ (by norm_num) (by omega)) (by positivity)
    _ = _ := (mul_pow _ _ _).symm
    _ ≤ P^t := pow_le_pow_left₀ (by positivity) hb _
    _ ≤ _ := pow_le_pow_right₀ hP hm

def discount (X Y : ℝ) (o t m : ℕ) := fall Y o t + fall X 100 m

theorem discount_nonneg (hx : 0 ≤ X) (hy : 0 ≤ Y) (o t m : ℕ) : 0 ≤ discount X Y o t m :=
  add_nonneg (fall_nonneg hy _ _) (fall_nonneg hx _ _)

theorem Setup.gain {a v : ℝ} {t : ℕ} (h : Setup i j ν R g W m l d J C L s η)
    (hP : 1 ≤ P) (ha : 2*a ≤ P^m) (hv : v ≤ P^m * fall Y o t) :
    Fee.gain l d a v ≤ P^m * discount (R/W:ℝ) Y o t m := by
  rw [Fee.gain,discount,mul_add]
  refine add_le_add hv ((mul_le_mul_of_nonneg_right ha (Fee.remainder_nonneg _ _)).trans
    (mul_le_mul_of_nonneg_left h.tail (by positivity)))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Estimate
end
