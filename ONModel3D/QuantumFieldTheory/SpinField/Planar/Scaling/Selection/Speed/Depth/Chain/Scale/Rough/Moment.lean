module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Rough.Probe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The first two time derivatives require exactly the first two
generators of the sampling window. The same starting time works
for all three tests, even if their seminorms vary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Rough

open Critical NonGaussian Filter MeasureTheory
open Speed (spacing)
open Observation (generator)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest}
    {d : Spacing} {x : ℝ}

structure Square (ν : ProbabilityMeasure Ω) (F : Ω → ℝ) (K : ℝ) : Prop where
  continuous : Continuous F
  bound : (∫ σ, (F σ)^2 ∂ν.toMeasure) ≤ K

namespace Square

variable {F G : Ω → ℝ} {K L M u a : ℝ}

theorem mono (h : Square ν F K) (hk : K ≤ L) : Square ν F L :=
  ⟨h.continuous,h.bound.trans hk⟩

theorem integrable (h : Square ν F K) : Integrable (fun σ => (F σ)^2) ν.toMeasure :=
  (h.continuous.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem sub (hf : Square ν F (K*u)) (hg : Square ν G (L*u)) (ha : |a| ≤ M) :
    Square ν (fun σ => F σ - a * G σ) ((2*(K+M^2*L))*u) := by
  have hc := hf.continuous.sub ((continuous_const (y := a)).mul hg.continuous)
  refine ⟨hc,?_⟩
  have hi := (hf.integrable.add (hg.integrable.const_mul (M^2))).const_mul 2
  refine (integral_mono ((hc.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
    hi (fun σ => ?_)).trans ?_
  · change (F σ-a*G σ)^2 ≤ 2*((F σ)^2+M^2*(G σ)^2)
    have ham : a^2 ≤ M^2 := (sq_le_sq.mpr (ha.trans (le_abs_self _)))
    nlinarith only [sq_nonneg (F σ+a*G σ),mul_le_mul_of_nonneg_right ham (sq_nonneg (G σ))]
  rw [integral_const_mul,integral_add' hf.integrable (hg.integrable.const_mul _),
    integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (add_le_add hf.bound
    (mul_le_mul_of_nonneg_left hg.bound (sq_nonneg M))) zero_le_two).trans_eq (by ring)

end Square

theorem moments (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (d : Spacing) :
    ∃ C ≥ (0:ℝ), ∀ᶠ x in atTop, ∀ (j : Fin 2) (f : RealTest) (B : ℝ),
      testSize f ≤ B → testSize (generator f) ≤ B →
      testSize (generator (generator f)) ≤ B →
      Square ν (Seed.input ν S p d j f x) (C*B^2) ∧
      Square ν (Seed.velocity ν S p d j f x) (C*B^2) ∧
      Square ν (acceleration ν S p d j f x) (C*B^2) := by
  obtain ⟨D,hD,hi⟩ := input_bound hν hS hp d
  obtain ⟨M,hM,hr⟩ := rate_bound hν hS hp
  let E := 2*(D+M^2*D)
  let F := 2*(2*(E+M^2*D)+M^2*E)
  let C := max D (max E F)
  refine ⟨C,hD.trans (le_max_left _ _),?_⟩
  filter_upwards [hi,hr,Observation.eventually_pos hν hS hp]
    with x hx hr' hpos j f B hf hg hh
  have hs (q : RealTest) (h : testSize q ≤ B) :
      Square ν (Seed.input ν S p d j q x) (D*B^2) := by
    have hc : Continuous (fun σ : Ω => (x,σ)) := continuous_const.prodMk continuous_id
    exact ⟨continuous_iff_continuousAt.mpr fun σ =>
        (Seed.continuousAt_input hS d j q hpos σ).comp hc.continuousAt,
      (hx j q).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (apply_nonneg _ _) h 2) hD)⟩
  have hu := hs f hf
  have hv := hs (generator f) hg
  have hw : Square ν (Seed.velocity ν S p d j f x) (E*B^2) := hv.sub hu hr'.1
  have hw' : Square ν (Seed.velocity ν S p d j (generator f) x) (E*B^2) :=
    (hs _ hh).sub hv hr'.1
  have ha := ((hw'.sub hu hr'.2).sub hw hr'.1)
  have ht : Square ν (acceleration ν S p d j f x) (F*B^2) := by
    unfold acceleration
    simp only [← sub_sub]
    exact ha
  exact ⟨hu.mono (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)),
    hw.mono (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (sq_nonneg _)),
    ht.mono (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (sq_nonneg _))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Rough
end
