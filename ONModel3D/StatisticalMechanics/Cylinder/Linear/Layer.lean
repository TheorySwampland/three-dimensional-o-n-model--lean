module

public import ONModel3D.StatisticalMechanics.Cylinder.Linear.Mirror
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Plancherel
import Mathlib.Tactic

/-! Real one-layer observations of an even prism have reflection positive
cyclic correlations under the homogeneous field law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Linear

open MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Activation
open FixedCenter.Large.Spectrum (step len Hankel)
open Concentration (Axis)

variable {N : ℕ+} {T : Type} [AddCommGroup T] {p : Site →+ T}
  {d : Fin 3} {n : ℕ} (A : Axis (step p) d n)
  {E : Type}

/-- Translate a test on the zeroth layer. -/
def sample (F : (T → Spin N) → E) (a : ZMod n) (σ : T → Spin N) :=
  F (torusShift (A.lift a) σ)

theorem sample_zero (F : (T → Spin N) → E) (σ : T → Spin N) :
    sample A F 0 σ = F σ := by
  apply congrArg F
  funext x
  simp only [torusShift, map_zero, zero_add]

theorem sample_shift (F : (T → Spin N) → E) (a b : ZMod n) (σ : T → Spin N) :
    sample A F b (torusShift (A.lift a) σ) = sample A F (a + b) σ := by
  apply congrArg F
  funext x
  simp only [torusShift, map_add, add_assoc]

theorem sample_reflect {F : (T → Spin N) → E} (hd : DependsOn F {x | A.coord x = 0})
    (a : ZMod n) (σ : T → Spin N) :
    sample A F a (σ ∘ A.reflect 0) = sample A F (-1 - a) σ := by
  apply hd
  intro x hx
  change A.coord x = 0 at hx
  change σ (A.reflect 0 (A.lift a + x)) = σ (A.lift (-1 - a) + x)
  refine congrArg σ ?_
  rw [Axis.reflect, map_add A.coord, A.right, hx]
  simp only [map_add, map_sub, map_neg, map_zero]
  abel

theorem sample_reverse {F : (T → Spin N) → E} (hd : DependsOn F {x | A.coord x = 0})
    (a : ZMod n) (σ : T → Spin N) :
    sample A F a (σ ∘ reverse A) = sample A F (-a) σ := by
  apply hd
  intro x hx
  change A.coord x = 0 at hx
  change σ (reverse A (A.lift a + x)) = σ (A.lift (-a) + x)
  refine congrArg σ ?_
  rw [reverse_apply, map_add A.coord, A.right, hx, add_zero, map_add, map_neg]
  abel

theorem continuous_sample [TopologicalSpace E] {F : (T → Spin N) → E} (hc : Continuous F)
    (a : ZMod n) : Continuous (sample A F a) :=
  hc.comp (continuous_torusShift _ _)

variable [Fintype T] {β h : ℝ} {e : Fin N} {F : (T → Spin N) → ℝ}

def corr (β : ℝ) (e : Fin N) (h : ℝ) (F : (T → Spin N) → ℝ) (a : ZMod n) :=
  ∫ σ, F σ * sample A F a σ ∂(fieldLaw β p e h).toMeasure

theorem two (β : ℝ) (e : Fin N) (h : ℝ) (hc : Continuous F) (a b : ZMod n) :
    (∫ σ, sample A F a σ * sample A F b σ ∂(fieldLaw β p e h).toMeasure) =
      corr A β e h F (b-a) := by
  have hs := (stationary_fieldLaw β p e h).integral_shift (A.lift a)
    (hc.mul (continuous_sample A hc (b-a)))
  change (∫ σ, sample A F a σ * sample A F (b-a) (torusShift (A.lift a) σ)
    ∂(fieldLaw β p e h).toMeasure) = _ at hs
  simp only [sample_shift, add_sub_cancel] at hs
  exact hs

theorem corr_neg (β : ℝ) (e : Fin N) (h : ℝ) (hc : Continuous F) (a : ZMod n) :
    corr A β e h F (-a) = corr A β e h F a := by
  have hs := two A β e h hc a 0
  simp only [sample_zero, zero_sub, mul_comm (sample A F a _)] at hs
  exact hs.symm

theorem hankel {m : ℕ} (B : Axis (step p) d (len m)) (hβ : 0 ≤ β) (e : Fin N) (h : ℝ)
    (hc : Continuous F) (hd : DependsOn F {x | B.coord x = 0}) :
    Hankel m (fun k => corr B β e h F k) := by
  intro w
  let J := Finset.range (m+1)
  let G (σ : T → Spin N) := ∑ a ∈ J, w a * sample B F a σ
  have hg : Continuous G := continuous_finsetSum _ fun a _ =>
    (continuous_sample B hc a).const_mul _
  have hD : DependsOn G {x | B.lower 0 x} := by
    intro σ τ he
    refine Finset.sum_congr rfl fun a ha => congrArg (w a * ·) (hd ?_)
    intro x hx
    change B.coord x = 0 at hx
    apply he
    have ha' := Finset.mem_range.mp ha
    change (B.coord (B.lift (a : ZMod (len m)) + x) - 0).val < len m / 2
    rw [map_add, B.right, hx, add_zero, sub_zero, ZMod.val_cast_of_lt (by unfold len; omega)]
    unfold len
    omega
  have hp := reflection B (show Even (len m) from even_two_mul _) hβ e h hg hD
  have he (σ : T → Spin N) :
      G σ * G (σ ∘ B.reflect 0) =
        ∑ a ∈ J, ∑ b ∈ J, (w a * w b) *
          (sample B F a σ * sample B F (-1 - b) σ) := by
    simp only [G, sample_reflect B hd, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
  simp only [he] at hp
  have hi (a b : ℕ) : Integrable (fun σ => (w a * w b) *
      (sample B F a σ * sample B F (-1 - b) σ)) (fieldLaw β p e h).toMeasure :=
    (((continuous_sample B hc _).mul
      (continuous_sample B hc _)).const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ => hi a b)] at hp
  refine hp.trans_eq (Finset.sum_congr rfl fun a _ => ?_)
  rw [integral_finsetSum _ (fun b _ => hi a b)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul, two B β e h hc, show -1 - (b : ZMod (len m)) - a =
    -((a + b + 1 : ℕ) : ZMod (len m)) by push_cast; ring, corr_neg B β e h hc]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Linear
end
