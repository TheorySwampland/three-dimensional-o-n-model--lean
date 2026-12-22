module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation.Visit

/-! Splitting the labelled bond copies into exposed and residual lists
in the vacuum loop decomposition of `ising-i/trace.md`. Each occurrence
chooses a list independently. Order within either list is inherited. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Loop

open Bridge.Orientation

variable {I : Type}

/-- Sum over the two choices for every labelled bond copy. -/
def split : List (I × I) → (List (I × I) → List (I × I) → ℝ) → ℝ
  | [], F => F [] []
  | e::l, F => split l (fun d r => F (e::d) r + F d (e::r))

variable [DecidableEq I]

/-- The internal degree, before adding the external labels. -/
def degreeNat (v : I) : List (I × I) → ℕ
  | [] => 0
  | (x,z)::l => degreeNat v l + (if x = v then 1 else 0) + (if z = v then 1 else 0)

theorem degreeNat_cast (v : I) (l : List (I × I)) :
    (degreeNat v l : ℝ) = degree v l := by
  induction l with
  | nil => simp [degreeNat,degree]
  | cons e l ih =>
    obtain ⟨x,z⟩ := e
    simp only [degreeNat,Nat.cast_add,apply_ite Nat.cast,Nat.cast_zero,Nat.cast_one,degree,
      leg,apply_ite Int.cast,Int.cast_zero,Int.cast_one,ih]

/-- The reciprocal rising factorial at each site. The powers count both
the incidences in the residual list and the external legs. A vertex where
nothing is exposed contributes an empty product. -/
def factor [Fintype I] (y : I) (d r : List (I × I)) (ends : List I) : ℝ :=
  if degreeNat y r = 0 ∧ y ∉ ends then
    ∏ v, ∏ k ∈ Finset.range (degreeNat v d / 2),
      2 * ((k : ℝ) + 1) / (degree v r + (ends.count v : ℝ) + 2 * ((k : ℝ) + 1))
  else 0

theorem factor_nonneg [Fintype I] (y : I) (d r : List (I × I)) (ends : List I) :
    0 ≤ factor y d r ends := by
  unfold factor
  split
  · refine Finset.prod_nonneg fun v _ => Finset.prod_nonneg fun k _ => ?_
    have h := degree_nonneg v r
    positivity
  · exact le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Loop
end
