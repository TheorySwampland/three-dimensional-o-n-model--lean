module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Crossing.Profile

/-! The cost of completing at the crossing step is paid once, independently
of the number of screened intervals. The magnetic density cancels
before averaging over the auxiliary variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Crossing

open MeasureTheory Filter Bridge Threshold Budget
open scoped ENNReal Classical

def expense (c : ℝ) := 4 * NearLeg.factor / (Real.exp (-(6*betaChi))*c)

theorem expense_pos {c : ℝ} (hc : 0 < c) : 0 < expense c := by
  have hp := NearLeg.factor_pos
  unfold expense
  positivity

private theorem remove_density {X U R c : ℝ} {M : ℝ≥0∞}
    (hc : 0 < c) (hx : 0 < X) (hu : 0 < U) (hr : 0 < R)
    (h : ENNReal.ofReal (R/4/U) * (ENNReal.ofReal (Real.exp (-(6*betaChi))) *
      ENNReal.ofReal (c*X)) ≤ ENNReal.ofReal (NearLeg.factor*X) * M) :
    ENNReal.ofReal (R/U) ≤ ENNReal.ofReal (expense c) * M := by
  let Z := Real.exp (-(6*betaChi))*c*X/4
  have hz : 0 < Z := by unfold Z; positivity
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hz).ne'
    ENNReal.ofReal_ne_top).mp
  rw [← mul_assoc,← ENNReal.ofReal_mul hz.le,← ENNReal.ofReal_mul hz.le,
    show Z * expense c = NearLeg.factor*X by unfold Z expense; field_simp]
  refine le_trans (le_of_eq ?_) h
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold Z
  ring

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {Λ : Finset Site} {L R D : ℕ} {a b : ↥Λ} {U c : ℝ} {f : Site → ℝ}
local notation "g" => freeGraph betaChi_pos.le Λ

def confined (a b : ↥Λ) (L R : ℕ) (w : List ↥Λ) :=
  if ∀ j ∈ w, j.val ∈ box (L*R) then ordinary g 1 a b w else 0

theorem confined_le (a b : ↥Λ) (L R : ℕ) (w : List ↥Λ) :
    confined a b L R w ≤ ordinary g 1 a b w := by
  unfold confined
  split <;> simp

theorem fixed (hν : IsFreeBoundaryState betaChi ν) (hR : 2 ≤ R) (hD : 2 ≤ D)
    (ha : a.val = -pole D R) (hb : b.val = pole D R) (hc : 0 < c)
    (hconf : ENNReal.ofReal (c * boxDensity ν R) ≤ ∑' w, confined a b L R w)
    (hf : Profile f R U) (hu : 0 < U) (W : ↥Λ → List ↥Λ → ℝ≥0∞)
    (hw : ∀ j ∈ ends Λ L R, ∀ w, Peak (fun x : ↥Λ => f x.val) j w → 1 ≤ W j w) :
    ENNReal.ofReal ((R:ℝ)/U) ≤ ENNReal.ofReal (expense c) *
      ∑ j ∈ ends Λ L R, ∑' w, W j w * ordinary g 1 a j w := by
  have hr : 0 < R := by omega
  refine remove_density hc (boxDensity_pos hν hr) hu (Nat.cast_pos.mpr hr)
    (le_trans (mul_le_mul_right (mul_le_mul_right hconf _) _) ?_)
  refine count (F := fun j => f j.val) W (confined_le a b L R)
    (hf.start hD ha) (hf.opposite hD hb) hu (fun _ _ h => hf.step h)
    ?_ (fun _ hj => suffix_upper hν hr hD hb hj) hw
  intro w hn j hj h₀ i hi hij
  have h : ∀ j ∈ w, j.val ∈ box (L*R) := by
    by_contra h
    exact hn (ite_eq_right h)
  exact hf.crosses hR (h _ hj) h₀ hi hij

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Crossing
end
