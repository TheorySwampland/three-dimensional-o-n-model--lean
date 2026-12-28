module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Resample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd.Reading

/-!
# Local tests and absolute moments in a free cube
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Posterior

open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal


open QFTInfra.LatticeMaximalCorrelation (shift)
open StatisticalMechanics (move mem_move)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s k : ℕ}
  {X Y H : Observable} {A B C K p : ℝ}


variable {ι : Type} {x : Site}

theorem Local.smul (h : Local r X) (a : ℝ) : Local r (a • X) :=
  ⟨h.bounded.smul a, fun _ _ he => congrArg (a * ·) (h.depends he)⟩

theorem Local.add (h : Local r X) (g : Local r Y) : Local r (X + Y) :=
  ⟨h.bounded.add g.bounded, fun _ _ he => congrArg₂ (· + ·) (h.depends he) (g.depends he)⟩

theorem Local.mul (h : Local r X) (g : Local r Y) : Local r (X * Y) :=
  ⟨h.bounded.mul g.bounded, fun _ _ he => congrArg₂ (· * ·) (h.depends he) (g.depends he)⟩

theorem Local.sum {s : Finset ι} {F : ι → Observable}
    (h : ∀ i ∈ s, Local r (F i)) : Local r (∑ i ∈ s, F i) := by
  refine ⟨Odd.bounded_sum (fun i hi => (h i hi).bounded), ?_⟩
  intro σ τ he
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i hi => (h i hi).depends he

theorem Local.translate (h : Local r X) (hx : x ∈ box s) : Local (r+s) (shift x X) := by
  refine ⟨h.bounded.translate _, ?_⟩
  intro σ τ he
  exact h.depends fun _ hu => he _ (Cut.box_subset (add_comm s r).le (add_mem hx hu))

def magnitude (k : ℕ) (X : Observable) : Observable := fun ω => |X ω| ^ k

def normMoment (r k : ℕ) (X : Observable) :=
  ∫ ω, |X ω|^k ∂(freeCube r).toMeasure

theorem normMoment_nonneg (r k : ℕ) (X : Observable) : 0 ≤ normMoment r k X :=
  integral_nonneg fun _ => by positivity

theorem Local.magnitude (h : Local r X) (k : ℕ) : Local r (magnitude k X) :=
  ⟨Odd.bounded_pow h.bounded k, fun _ _ he => congrArg (fun z : ℝ => |z|^k) (h.depends he)⟩

theorem Local.integrable (h : Local r X) (s : ℕ) : Integrable X (freeCube s).toMeasure :=
  h.bounded.integrable _

theorem Local.int_pow (h : Local r X) (s k : ℕ) :
    Integrable (fun ω => |X ω|^k) (freeCube s).toMeasure :=
  (h.magnitude k).integrable _

theorem normMoment_smul (r k : ℕ) (c : ℝ) (X : Observable) :
    normMoment r k (c • X) = |c|^k * normMoment r k X := by
  simp only [normMoment, Pi.smul_apply, smul_eq_mul, abs_mul, mul_pow, integral_const_mul]

theorem Costs.moment (h : Costs n C A) (hr : n ≤ r) (hs : 2*r ≤ s)
    (hx : x ∈ box s) (hX : Local r X) (k : ℕ) :
    normMoment s k (shift x X) ≤ C * normMoment r k X := by
  have hh := h.one hr hs hx (hX.magnitude k)
  simpa only [normMoment, magnitude, shift, Function.comp_apply, abs_pow, abs_abs] using hh

theorem normMoment_first (hX : Local r X) :
    (∫ ω, |X ω| ∂(freeCube r).toMeasure) ≤ 1 + normMoment r 2 X := by
  have hi := (integrable_const (μ := (freeCube r).toMeasure) (1:ℝ)).add (hX.int_pow r 2)
  have hh : ∀ ω, |X ω| ≤ 1 + |X ω|^2 := fun ω => by nlinarith [sq_nonneg (|X ω| - 1/2)]
  refine (integral_mono (hX.integrable r).abs hi hh).trans_eq ?_
  rw [integral_add' (integrable_const _) (hX.int_pow r 2), integral_const, probReal_univ, one_smul]
  rfl

theorem normMoment_eleven (hX : Local r X) {δ : ℝ} (hd : 0 < δ) :
    normMoment r 11 X ≤ δ * normMoment r 12 X + (δ⁻¹)^11 := by
  have hi := ((hX.int_pow r 12).const_mul δ).add (integrable_const ((δ⁻¹)^11))
  have hh (ω) : |X ω|^11 ≤ δ * |X ω|^12 + (δ⁻¹)^11 := by
    by_cases hb : |X ω| ≤ δ⁻¹
    · exact (pow_le_pow_left₀ (abs_nonneg _) hb 11).trans
        (le_add_of_nonneg_left (by positivity))
    · have he := mul_le_mul_of_nonneg_right
        ((inv_le_iff_one_le_mul₀ hd).mp (le_of_not_ge hb)) (by positivity : 0 ≤ |X ω|^11)
      linarith only [he, show 0 ≤ (δ⁻¹)^11 by positivity]
  refine (integral_mono (hX.int_pow r 11) hi hh).trans_eq ?_
  rw [integral_add' ((hX.int_pow r 12).const_mul δ) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Posterior
end
