module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Weight

/-!
# The two admissible exploration steps

Testing a single center preserves the full conditional marginal by the
Gibbs tower. Testing a whole neighborhood preserves the same marginal
and makes the center's error score available immediately.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Probe

open MeasureTheory Critical NonGaussian Filter
open Gap.Report (Test)

namespace World

variable {Ω : Type} [MeasurableSpace Ω] {V₀ V U : Finset Site} {x y : Ω} {v : Site}
    {f g : Ω → ℝ} {A B C D : ℝ} (P : World Ω V₀)

def mean (V : Finset Site) (x : Ω) (f : Ω → ℝ) := ∫ z, f z ∂(P.law V x).toMeasure

def gap (V : Finset Site) (x y : Ω) (v : Site) :=
  P.mean V x (P.score v) + P.mean V y (P.score v)

def value (V : Finset Site) (x y : Ω) (f g : Ω → ℝ) :=
  P.mean V x f - P.mean V y g

theorem write_mean (x : Ω) (hf : Test f A) :
    (∫ z, P.mean (V.erase v) (P.write v x z) f ∂(P.law V x).toMeasure) =
      P.mean V x f := by
  refine Eq.trans (integral_congr_ae ?_) (P.tower (Finset.erase_subset v V) x hf)
  filter_upwards [P.stay V x] with z hz
  have he : P.toBlocks.fixed (V.erase v) (P.write v x z) z := by
    intro u hu
    by_cases h : u = v
    · subst u
      exact P.same ..
    · have ho : u ∉ V := fun ht => hu (Finset.mem_erase.mpr ⟨h,ht⟩)
      exact (P.equiv u).trans (P.other v x z u h) ((P.equiv u).symm (hz u ho))
  unfold mean
  rw [P.congr he]

theorem single (hf : Test f A) (hg : Test g B)
    (hv₀ : v ∈ V₀) (hv : v ∈ V)
    (he : ∀ u ∉ V, ‖u-v‖ ≤ 3 → P.agree u x y)
    (hd : 0 ≤ D)
    (hs : ∀ z, P.value (V.erase v) (P.write v x z) (P.write v y z) f g ≤ C)
    (ha : ∀ z w, P.value (V.erase v) (P.write v x z) (P.write v y w) f g ≤ C + D) :
    P.value V x y f g ≤ C + D * (2 * P.gap V x y v) := by
  have : Nonempty Ω := ⟨x⟩
  unfold value
  rw [← P.write_mean (v := v) x hf, ← P.write_mean (v := v) y hg]
  refine single_block (same := P.agree v)
    ((P.test (V.erase v) hf).comp (P.measurable v x))
    ((P.test (V.erase v) hg).comp (P.measurable v y)) hd hs ha ?_ ?_
  · intro z w hzw
    simp only [P.depends v y z w hzw]
  · exact fun _ ht hl => P.probe hv₀ hv he ht hl

theorem bulk (hf : Test f A) (hg : Test g B) (hu : U ⊆ V)
    (h : ∀ z w, P.toBlocks.fixed V z x → P.toBlocks.fixed V w y →
      P.value U z w f g ≤ C - D * (P.score v z + P.score v w)) :
    P.value V x y f g ≤ C - D * P.gap V x y v := by
  have he := bulk_block (P := (P.law V x).toMeasure) (Q := (P.law V y).toMeasure)
    (C := C) (D := D) (P.test U hf) (P.test U hg) (P.managed v)
    ((P.stay V x).mono fun z hz => (P.stay V y).mono fun w hw => h z w hz hw)
  rw [P.tower hu x hf,P.tower hu y hg] at he
  exact he

theorem single_price (hf : Test f A) (hg : Test g B)
    (hv₀ : v ∈ V₀) (hv : v ∈ V)
    (he : ∀ u ∉ V, ‖u-v‖ ≤ 3 → P.agree u x y)
    (hq : P.gap V x y v ≤ threshold) {m n : ℕ} {t : ℝ}
    (hs : ∀ z, P.value (V.erase v) (P.write v x z) (P.write v y z) f g ≤
      C + price m (n+1) t)
    (ha : ∀ z w, P.value (V.erase v) (P.write v x z) (P.write v y w) f g ≤
      C + price (m+1) (n+1) t) :
    P.value V x y f g ≤ C + price m n t := by
  let D := price m (n+1) t * (Real.exp charge - 1)
  have hd : 0 ≤ D := mul_nonneg (price_pos ..).le
    (sub_nonneg.mpr (Real.one_le_exp charge_pos.le))
  refine (P.single hf hg hv₀ hv he hd hs (fun z w => (ha z w).trans_eq ?_)).trans ?_
  · rw [price_cross]
    unfold D
    ring
  · have hh := mul_le_mul_of_nonneg_left (small_step hq) (price_pos m n t).le
    unfold D
    rw [price_same]
    linarith

theorem bulk_price (hf : Test f A) (hg : Test g B) (hu : U ⊆ V)
    (hq : threshold ≤ P.gap V x y v) {m m' n : ℕ} {t : ℝ} (hm : m' ≤ m + 1000)
    (h : ∀ z w, P.toBlocks.fixed V z x → P.toBlocks.fixed V w y →
      P.value U z w f g ≤ C + price m' (n+1) (t + (P.score v z + P.score v w))) :
    P.value V x y f g ≤ C + price m n t := by
  let R := price m n t * Real.exp (1000 * charge - decay)
  refine (P.bulk (C := C + R) (D := R / 4) (v := v) hf hg hu ?_).trans ?_
  · intro z w hz hw
    have hl := add_nonneg (P.positive v z) (P.positive v w)
    have hr : P.score v z + P.score v w ≤ 2 := by
      have he (a) := (le_abs_self _).trans ((P.managed v).2 a)
      linarith [he z, he w]
    refine (h z w hz hw).trans ((add_le_add le_rfl (price_bulk hm n t hl hr)).trans_eq ?_)
    unfold R
    ring
  · have hh := mul_le_mul_of_nonneg_left (large_step hq) (price_pos m n t).le
    unfold R
    linarith

end World

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Probe
end
