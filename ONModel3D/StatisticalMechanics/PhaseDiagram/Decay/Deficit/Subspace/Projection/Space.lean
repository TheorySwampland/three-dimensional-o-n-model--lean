module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Projection.Estimate
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The restricted monomials of a complete parity cell and their orthonormal
coordinates, positive/coarse.md. All coordinates are extended by zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Projection

open Finset

abbrev Ambient (C : Finset Site) := EuclideanSpace ℝ ↥C

/-- Point evaluation with zero extension outside the cell. -/
def value (C : Finset Site) (x : Site) : Ambient C →ₗ[ℝ] ℝ where
  toFun v := if h : x ∈ C then v ⟨x,h⟩ else 0
  map_add' u v := by by_cases h : x ∈ C <;> simp [h]
  map_smul' a v := by by_cases h : x ∈ C <;> simp [h]

variable {C : Finset Site} {x o : Site} {k d : ℕ}

theorem value_mem (hx : x ∈ C) (v : Ambient C) : value C x v = v ⟨x,hx⟩ :=
  dite_eq_left hx

theorem value_zero (hx : x ∉ C) (v : Ambient C) : value C x v = 0 :=
  dite_eq_right hx

theorem value_inner (v w : Ambient C) :
    ∑ x ∈ C, value C x v * value C x w = inner ℝ v w := by
  rw [← sum_coe_sort C, EuclideanSpace.inner_eq_star_dotProduct]
  refine sum_congr rfl fun x _ => ?_
  rw [value_mem x.property, value_mem x.property, Pi.star_apply, star_trivial, mul_comm]

/-- A coordinate monomial restricted to the cell. -/
def power (C : Finset Site) (e : Triple) : Ambient C :=
  WithLp.toLp 2 fun x => ∏ c, (x.val c:ℝ)^e c

theorem value_power (hx : x ∈ C) (e : Triple) :
    value C x (power C e) = ∏ c, (x c:ℝ)^e c := by
  rw [value_mem hx]
  rfl

/-- The coordinate degrees are separately bounded by `k - 1`. -/
def space (k : ℕ) (C : Finset Site) : Submodule ℝ (Ambient C) :=
  Submodule.span ℝ {v | ∃ e : Triple, (∀ c, e c < k) ∧ power C e = v}

theorem power_mem (C : Finset Site) {e : Triple} (he : ∀ c, e c < k) :
    power C e ∈ space k C := Submodule.subset_span ⟨e,he,rfl⟩

theorem fits_of_mem (hd : 1 ≤ d) {v : Ambient (cell o d x)} (hv : v ∈ space k (cell o d x)) :
    Fits o d k x fun y => value (cell o d x) y v := by
  unfold space at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨e,he,rfl⟩ := hv
    intro q hq
    simp only [value_power (mem_cell_self o hd x)]
    refine Eq.trans ?_ (Fits.monomial o d x he q hq)
    exact sum_congr rfl fun i hi => congrArg (coeff k i * ·)
      (value_power (sample_mem o hd x hq hi) e)
  | zero => simpa only [map_zero] using Fits.zero o d k x
  | add u v _ _ hu hv => simpa only [map_add] using hu.add hv
  | smul a v _ hv => simpa only [map_smul, smul_eq_mul] using hv.mul a

/-- Indices of the nonzero orthonormal directions retained on one cell. -/
abbrev Index (k : ℕ) (C : Finset Site) := Fin (Module.finrank ℝ (space k C))

def basis (k : ℕ) (C : Finset Site) : OrthonormalBasis (Index k C) ℝ (space k C) :=
  stdOrthonormalBasis ℝ (space k C)

def coord (k : ℕ) (C : Finset Site) (i : Index k C) (x : Site) : ℝ :=
  value C x (basis k C i).val

theorem coord_zero (hx : x ∉ C) (i : Index k C) : coord k C i x = 0 :=
  value_zero hx _

theorem coord_dot (i j : Index k C) :
    ∑ x ∈ C, coord k C i x * coord k C j x = if i = j then 1 else 0 := by
  rw [← (basis k C).inner_eq_ite i j, Submodule.coe_inner]
  exact value_inner _ _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Projection
end
