module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour.Test

/-! Restriction to finite boxes in the two half-spaces and reflection
Cauchy–Schwarz for a word test and a magnetic square. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour

open Finset MeasureTheory Filter
open Fat
open Mass (Space)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection (complex_sq_le)
open scoped ComplexConjugate
open scoped Classical ENNReal Topology


variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {i j : Fin N} {D R b n m g : ℕ} {x : Cell}

theorem min_half (D b g : ℕ) : half D b g = half D (min b g) g := by
  have h : g - b = g - min b g := by omega
  rw [half, half, h]

theorem side_anti : Antitone side :=
  fun _ _ h => pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem below (hx : x ∈ half D b g) {p : Space} (hp : p ∈ room g x) : p 0 ≤ -side b := by
  rw [min_half] at hx
  exact (room_half (min_le_right _ _) hx hp).trans
    (neg_le_neg (side_anti (min_le_left _ _)))

/-- The support is on the positive side. -/
def Right (f : Space → ℝ) : Prop := ∀ p ∈ tsupport f, 0 ≤ p 0

def leftBox (D R : ℕ) : Finset Site := (box ((4 * D + 1) * R)).filter fun x => x 0 ≤ 0

def rightBox (D R : ℕ) : Finset Site := (box ((4 * D + 1) * R)).filter fun x => 0 ≤ x 0

theorem value_local {A : Finset Site} {d : Chain.Paint N}
    (ha : ∀ x ∈ (Chain.sample R (4 * D + 1) d.window).support, x ∈ A)
    {s t : SpinConfiguration N} (he : Set.EqOn s t A) :
    d.value i j ν (4 * D + 1) R s = d.value i j ν (4 * D + 1) R t := by
  rw [Chain.Paint.value, Chain.Paint.value, Finsupp.sum, Finsupp.sum]
  exact congrArg (· / _) (sum_congr rfl fun x hx => by rw [he (ha x hx)])

variable (E : Frame N)

theorem test_local (hR : 0 < R) (a : Fin n → ℝ) {w : Fin n → Word}
    (hw : ∀ k, Valid D b g (w k)) (s t : SpinConfiguration N)
    (he : Set.EqOn s t (leftBox D R)) :
    test E i j ν D R g a w s = test E i j ν D R g a w t := by
  have hr : (0 : ℝ) < R := by exact_mod_cast hR
  refine sum_congr rfl fun k _ => congrArg₂ (· * ·) rfl (prod_congr rfl fun v _ => ?_)
  refine value_local (d := tensor E ((w k).charge v) (bump g ((w k).place v))) (fun y hy => ?_) he
  obtain ⟨hy, hp⟩ := Chain.sample_support hy
  have h1 := below ((hw k).2 v).1 (Capacity.tsupport_bump g _ hp)
  rw [Tensor.point_apply, div_le_iff₀ hr] at h1
  have h2 : (y 0 : ℝ) ≤ 0 := h1.trans (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (side_pos _).le) hr.le)
  exact mem_filter.mpr ⟨hy, by exact_mod_cast h2⟩

theorem ordinary_local (hR : 0 < R) (a : ZMod 3) {f : Space → ℝ} (hf : Right f)
    {s t : SpinConfiguration N} (he : Set.EqOn s t (rightBox D R)) :
    (ordinary E a f).value i j ν (4 * D + 1) R s = (ordinary E a f).value i j ν (4 * D + 1) R t := by
  have hr : (0 : ℝ) < R := by exact_mod_cast hR
  refine value_local (d := ordinary E a f) (fun y hy => ?_) he
  obtain ⟨hy, hp⟩ := Chain.sample_support hy
  have h1 := hf _ hp
  rw [Tensor.point_apply, le_div_iff₀ hr, zero_mul] at h1
  exact mem_filter.mpr ⟨hy, by exact_mod_cast h1⟩

theorem magnetic_local (hR : 0 < R) (p : ZMod 3) (t : ℝ) {f f' : Fin m → Space → ℝ}
    (hf : ∀ k, Right (f k)) (hf' : ∀ k, Right (f' k)) (s u : SpinConfiguration N)
    (he : Set.EqOn s u (rightBox D R)) :
    magnetic E i j ν D R p t f f' s = magnetic E i j ν D R p t f f' u := by
  refine sum_congr rfl fun k _ => sum_congr rfl fun a _ => ?_
  rw [duo, duo, ordinary_local E hR a (hf k) he, ordinary_local E hR a (hf' k) he]

theorem cauchy (h : Threshold.BoundaryState β ν) (i j : Fin N) (hR : 0 < R)
    (a : Fin n → ℝ) {w : Fin n → Word} (hw : ∀ k, Valid D b g (w k)) (t : ℝ)
    {f f' : Fin m → Space → ℝ} (hf : ∀ k, Right (f k)) (hf' : ∀ k, Right (f' k)) :
    let X := test E i j ν D R g a w
    let Y := magnetic E i j ν D R 1 t f f'
    (∫ s, X s * conj (Y s) ∂ν.toMeasure).re ^ 2 ≤
      (∫ s, X s * conj (X (s ∘ flip)) ∂ν.toMeasure).re *
        (∫ s, Y s * conj (Y (s ∘ flip)) ∂ν.toMeasure).re := by
  intro X Y
  have hX : Continuous X := continuous_test E _ _ _ _ _
  have hY : Continuous Y := continuous_magnetic E _ _ _ _ _ _
  have hI (Z : SpinConfiguration N → ℂ) (hZ : Continuous Z) :
      (∫ s, Z s ∂ν.toMeasure).re = ∫ s, (Z s).re ∂ν.toMeasure :=
    (integral_re (hZ.integrable_of_hasCompactSupport (.of_compactSpace _))).symm
  rw [hI (fun s => X s * conj (Y s)) (hX.mul (Complex.continuous_conj.comp hY)),
    hI (fun s => X s * conj (X (s ∘ flip))) (hX.mul (continuous_reflect hX)),
    hI (fun s => Y s * conj (Y (s ∘ flip))) (hY.mul (continuous_reflect hY))]
  refine complex_sq_le (Growth.reflected h).1 (.axis 0) (le_refl 0) (leftBox D R).finite_toSet
    (fun x hx => ?_) (rightBox D R).finite_toSet (fun x hx => ?_) hX
    (test_local E hR a hw) hY (magnetic_local E hR 1 t hf hf')
  · change (Normal.axis 0).ht x ≤ 0
    rw [Normal.axis_ht]
    have := (mem_filter.mp hx).2
    omega
  · change 0 ≤ (Normal.axis 0).ht x
    rw [Normal.axis_ht]
    have := (mem_filter.mp hx).2
    omega

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour
end
