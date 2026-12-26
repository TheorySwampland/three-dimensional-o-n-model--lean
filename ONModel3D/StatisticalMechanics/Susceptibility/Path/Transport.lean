module

public import ONModel3D.StatisticalMechanics.Susceptibility.Path.Weight

/-! Forgetting some counts respects convolution. Marking a single occurrence
is a derivation, since the marked occurrence lies in one of the two pieces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path.Weight

open scoped ENNReal

variable {M K : Type} [AddCommMonoid M] [AddCommMonoid K]

def along (π : M →+ K) : Weight M →+* Weight K where
  toFun P := {
    read := fun F => P.read (fun x => F (π x))
    read_tsum := fun F => P.read_tsum fun i x => F i (π x)
    read_scale := fun _ _ => P.read_scale _ _ }
  map_one' := ext _ _ fun F => by simp
  map_mul' P Q := ext _ _ fun F => by simp only [mul_read, map_add]
  map_zero' := ext _ _ fun _ => rfl
  map_add' P Q := ext _ _ fun _ => rfl

theorem along_read (π : M →+ K) (P : Weight M) (F : K → ℝ≥0∞) :
    (along π P).read F = P.read fun x => F (π x) := rfl

@[simp] theorem along_point (π : M →+ K) (x : M) :
    along π (point x) = point (π x) := by
  exact ext _ _ fun _ => rfl

@[simp] theorem along_scalar (π : M →+ K) (a : ℝ≥0∞) :
    along π (scalar a) = scalar a := by
  exact ext _ _ fun F => by simp [along_read]

def mark (ν : M →+ ℝ≥0∞) : Weight M →+ Weight M where
  toFun P := {
    read := fun F => P.read fun x => ν x * F x
    read_tsum := fun F => by
      simp only [← ENNReal.tsum_mul_left]
      exact P.read_tsum fun i x => ν x * F i x
    read_scale := fun a F => by
      simp only [mul_left_comm _ a, P.read_scale] }
  map_zero' := ext _ _ fun _ => rfl
  map_add' P Q := ext _ _ fun _ => rfl

variable (ν : M →+ ℝ≥0∞)

theorem mark_read (P : Weight M) (F : M → ℝ≥0∞) :
    (mark ν P).read F = P.read fun x => ν x * F x := rfl

@[simp] theorem mark_point (x : M) :
    mark ν (point x) = scalar (ν x) * point x := by
  exact ext _ _ fun F => by simp [mark_read, scalar_mul_read]

@[simp] theorem mark_scalar (a : ℝ≥0∞) :
    mark ν (scalar a) = 0 := by
  exact ext _ _ fun F => by simp [mark_read]

theorem mark_mul (P Q : Weight M) :
    mark ν (P * Q) = mark ν P * Q + P * mark ν Q := by
  refine ext _ _ fun F => ?_
  simp only [mark_read, mul_read, add_read, map_add, add_mul, read_add, read_scale]

@[simp] theorem mark_one : mark ν 1 = 0 := by
  simpa using mark_scalar ν 1

@[simp] theorem point_zero : point (0 : M) = 1 := rfl

/-- Support tested by vanishing of all weights outside the given set. -/
def Supported (P : Weight M) (R : M → Prop) : Prop :=
  ∀ F : M → ℝ≥0∞, (∀ m, R m → F m = 0) → P.read F = 0

variable {P Q : Weight M} {R S U : M → Prop}

omit [AddCommMonoid M] in
theorem Supported.holds (h : P.Supported R) {x : M} (hx : P.mass x ≠ 0) : R x := by
  classical
  by_contra hn
  apply hx
  apply h
  intro y hy
  exact ite_eq_right fun he : x = y => hn (he.symm ▸ hy)

omit [AddCommMonoid M] in
theorem support_point {x : M} (h : R x) : (point x).Supported R :=
  fun _ hF => hF _ h

omit [AddCommMonoid M] in
theorem support_zero : (0 : Weight M).Supported R := fun _ _ => rfl

omit [AddCommMonoid M] in
theorem Supported.add (h : P.Supported R) (k : Q.Supported R) : (P + Q).Supported R := by
  intro F hF
  rw [add_read, h F hF, k F hF, zero_add]

omit [AddCommMonoid M] in
theorem support_sum {ι : Type} (s : Finset ι) {p : ι → Weight M} (h : ∀ i, (p i).Supported R) :
    (∑ i ∈ s, p i).Supported R := by
  intro F hF
  rw [sum_read]
  exact Finset.sum_eq_zero fun i _ => h i F hF

omit [AddCommMonoid M] in
theorem support_series {ι : Type} {p : ι → Weight M} (h : ∀ i, (p i).Supported R) :
    (series p).Supported R := by
  intro F hF
  rw [series_read]
  exact tsum_eq_zero_iff.mpr fun i => h i F hF

theorem Supported.mul (h : P.Supported R) (k : Q.Supported S)
    (hu : ∀ x y, R x → S y → U (x + y)) : (P * Q).Supported U := by
  intro F hF
  rw [mul_read]
  exact h _ fun x hx => k _ fun y hy => hF _ (hu x y hx hy)

theorem Supported.scale (h : P.Supported R) (a : ℝ≥0∞) :
    (scalar a * P).Supported R := by
  intro F hF
  rw [scalar_mul_read, h _ hF, mul_zero]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path.Weight
end
