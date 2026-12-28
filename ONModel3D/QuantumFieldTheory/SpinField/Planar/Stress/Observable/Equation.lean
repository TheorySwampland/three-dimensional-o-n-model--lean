module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Isotropy

/-!
# Local charge equations on the lattice

Each equation follows from just one Gibbs update and linearity of the
response on cylinder probes. No positivity of the response is used.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical NonGaussian MeasureTheory

variable {ι : Type} {X Y U : Observable} {c : Part} {L : Observable → Tensor}

namespace IsCylinderProbe

theorem zero : IsCylinderProbe 0 := IsScalarProbe.zero.cylinder

theorem combination (hX : IsCylinderProbe X) (hY : IsCylinderProbe Y) (a b : ℝ) :
    IsCylinderProbe (a • X + b • Y) := by
  obtain ⟨hX, r, hr⟩ := hX
  obtain ⟨hY, R, hR⟩ := hY
  exact ⟨(hX.smul a).add (hY.smul b), max r R, dependsOn_box_combination hr hR a b⟩

theorem smul (hX : IsCylinderProbe X) (a : ℝ) : IsCylinderProbe (a • X) := by
  simpa only [zero_smul, add_zero] using hX.combination hX a 0

theorem add (hX : IsCylinderProbe X) (hY : IsCylinderProbe Y) :
    IsCylinderProbe (X + Y) := by
  simpa only [one_smul] using hX.combination hY 1 1

theorem sub (hX : IsCylinderProbe X) (hY : IsCylinderProbe Y) :
    IsCylinderProbe (X - Y) := by
  simpa only [one_smul, neg_one_smul, sub_eq_add_neg] using hX.combination hY 1 (-1)

theorem sum (F : ι → Observable) (hF : ∀ i, IsCylinderProbe (F i))
    (s : Finset ι) : IsCylinderProbe (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (hF i).add ih

end IsCylinderProbe

namespace Charge

theorem balance_cylinder (β : ℝ) (k : Site →₀ ℤ) (x : Site) :
    IsCylinderProbe (balance β k x) :=
  ((cosine_cylinder k).smul _).sub
    ((IsCylinderProbe.sum _ (fun _ => (cosine_cylinder _).sub (cosine_cylinder _)) _).smul _)

end Charge

namespace IsCylinderDual

theorem map_zero (h : IsCylinderDual c U L) : L 0 = 0 := h.restrict.map_zero

theorem map_smul (h : IsCylinderDual c U L) (hX : IsCylinderProbe X) (a : ℝ) :
    L (a • X) = a • L X := by
  simpa only [zero_smul, add_zero] using h.linear hX hX a 0

theorem map_add (h : IsCylinderDual c U L) (hX : IsCylinderProbe X) (hY : IsCylinderProbe Y) :
    L (X + Y) = L X + L Y := by
  simpa only [one_smul] using h.linear hX hY 1 1

theorem map_sub (h : IsCylinderDual c U L) (hX : IsCylinderProbe X) (hY : IsCylinderProbe Y) :
    L (X - Y) = L X - L Y := by
  simpa only [one_smul, neg_one_smul, sub_eq_add_neg] using h.linear hX hY 1 (-1)

theorem map_sum (h : IsCylinderDual c U L) (F : ι → Observable) (hF : ∀ i, IsCylinderProbe (F i))
    (s : Finset ι) : L (∑ i ∈ s, F i) = ∑ i ∈ s, L (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, h.map_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, h.map_add (hF i) (.sum F hF s), ih]

open Charge

theorem balance_zero (h : IsCylinderDual c U L) (k : Site →₀ ℤ) (x : Site) :
    L (balance betaChi k x) = 0 := by
  rw [← h.gibbs (balance_cylinder _ _ _) {x}, gibbsAverage_balance, h.map_zero]

/-- The six-neighbor identity for an arbitrary integer charge of finite support. -/
theorem charge_equation (h : IsCylinderDual c U L) (k : Site →₀ ℤ) (x : Site) :
    (k x : ℝ) • L (cosine k) = (betaChi / 2) •
      ∑ d, (L (cosine (k - bond x d)) - L (cosine (k + bond x d))) := by
  let F := fun d => cosine (k - bond x d) - cosine (k + bond x d)
  have hF (d) : IsCylinderProbe (F d) := (cosine_cylinder _).sub (cosine_cylinder _)
  have hs := IsCylinderProbe.sum _ hF Finset.univ
  have he := h.balance_zero k x
  rw [balance, h.map_sub ((cosine_cylinder _).smul _) (hs.smul _),
    h.map_smul (cosine_cylinder _), h.map_smul hs, h.map_sum _ hF] at he
  simpa only [F, h.map_sub (cosine_cylinder _) (cosine_cylinder _)] using sub_eq_zero.mp he

end IsCylinderDual

open Charge

theorem Calibrated.charge_equation {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B : ℝ}
    {z : Spacing → Spacing} {D : Calibration} (h : Calibrated ν Δ B z D)
    (hν : IsFreeBoundaryState betaChi ν) (c : Part) (k : Site →₀ ℤ) (x : Site) :
    (k x : ℝ) • signedResponse D c (cosine k) = (betaChi / 2) •
      ∑ d, (signedResponse D c (cosine (k - bond x d)) -
        signedResponse D c (cosine (k + bond x d))) :=
  (h.isCylinderDual hν c).charge_equation k x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
