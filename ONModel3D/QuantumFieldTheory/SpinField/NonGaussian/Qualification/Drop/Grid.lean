module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Drop.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Drop.Plane
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A transverse square of side m^6, with lattice spacing 16r.
Three ranges of offsets suffice. Per row each range costs at most
a constant times m^4 g(r), from a total of m^12 entries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification

open MeasureTheory Threshold

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r q m N : ℕ}

def planeSite (r : ℕ) (a : Fin N × Fin N) : Site :=
  ![0, ↑(16*r : ℕ) * (a.1.val : ℤ), ↑(16*r : ℕ) * (a.2.val : ℤ)]

def neighbors (a : Fin N × Fin N) (q : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun b =>
    ((a.1.val : ℤ) - b.1.val).natAbs < q ∧ ((a.2.val : ℤ) - b.2.val).natAbs < q

theorem neighbors_card (a : Fin N × Fin N) (hq : 0 < q) :
    ((neighbors a q).card : ℝ) ≤ 9 * (q : ℝ)^2 :=
  Critical.Drop.neighbors_card a hq

theorem planeSite_zero (r : ℕ) (a : Fin N × Fin N) : planeSite r a 0 = 0 :=
  Critical.Drop.planeSite_zero r a

theorem planeSite_sub_one (r : ℕ) (a b : Fin N × Fin N) :
    ((planeSite r a - planeSite r b) 1).natAbs =
      16*r*((a.1.val : ℤ) - b.1.val).natAbs :=
  Critical.Drop.planeSite_sub_one r a b

theorem planeSite_sub_two (r : ℕ) (a b : Fin N × Fin N) :
    ((planeSite r a - planeSite r b) 2).natAbs =
      16*r*((a.2.val : ℤ) - b.2.val).natAbs :=
  Critical.Drop.planeSite_sub_two r a b

theorem short_outside (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r) (hq : 0 < q)
    {a b : Fin N × Fin N} (h : b ∉ neighbors a q) :
    planeDiff ν r r (planeSite r a - planeSite r b) ≤ 5 / (q : ℝ)^2 * axial ν r :=
  Critical.Drop.short_outside (regular hν) hr hq h

theorem short_entry (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r) (hm : 0 < m)
    (a b : Fin N × Fin N) :
    planeDiff ν r r (planeSite r a - planeSite r b) ≤
      (if b ∈ neighbors a (m^2) then axial ν r else 0) +
      (if b ∈ neighbors a (m^4) then 5 / (m : ℝ)^4 * axial ν r else 0) +
      5 / (m : ℝ)^8 * axial ν r :=
  Critical.Drop.short_entry (regular hν) hr hm a b

theorem short_row (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r) (hm : 0 < m)
    (a : Fin (m^6) × Fin (m^6)) :
    (∑ b : Fin (m^6) × Fin (m^6), planeDiff ν r r (planeSite r a - planeSite r b)) ≤
      59 * (m : ℝ)^4 * axial ν r :=
  Critical.Drop.short_row (regular hν) hr hm a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification
end
