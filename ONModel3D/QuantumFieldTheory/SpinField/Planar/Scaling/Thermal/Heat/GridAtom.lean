module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.FinTable

/-! A real density in each leg can have either sign. Splitting by
lattice cells gives the exact pointwise integrand before integration
in either copy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Quadrature.Grid

open MeasureTheory Set
open QFTInfra.Foundation (Point)

variable {m : ℕ} {K : Fin m → Set (Point 2)} (T : Grid K)

def index (x : Position m) (i : Fin m) : Site := T.site i (x i)

def atom (w : Fin m → Point 2 → ℝ) (j : Fin T.n) (i : Fin m) : Point 2 → ℝ :=
  (T.site i ⁻¹' {T.label j i}).indicator (w i)

variable {w : Fin m → Point 2 → ℝ}

theorem integrable (hw : ∀ i, IntegrableOn (w i) (K i)) (j : Fin T.n) (i : Fin m) :
    IntegrableOn (T.atom w j i) (K i) :=
  Integrable.indicator (hw i) ((measurableSet_singleton _).preimage (T.measurable i))

theorem entry (w : Fin m → Point 2 → ℝ) (x : Position m) (j : Fin T.n) :
    product (T.atom w j) x = if T.index x = T.label j then product w x else 0 := by
  classical
  unfold product
  split
  next he =>
    refine Finset.prod_congr rfl fun i _ => ?_
    exact indicator_of_mem (show x i ∈ T.site i ⁻¹' {T.label j i} from congrFun he i) _
  next he =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    exact indicator_of_notMem (show x i ∉ T.site i ⁻¹' {T.label j i} from hi) _

theorem expand (hs : ∀ i x, x ∉ K i → w i x = 0) (F : (Fin m → Site) → ℝ)
    (x : Position m) :
    (∑ j, product (T.atom w j) x * F (T.label j)) = product w x * F (T.index x) := by
  classical
  by_cases hx : ∀ i, x i ∈ K i
  · obtain ⟨j,hj⟩ := T.cover x hx
    change T.label j = T.index x at hj
    rw [Finset.sum_eq_single j]
    · rw [T.entry w x j,ite_eq_left hj.symm,hj]
    · intro k _ hk
      have hn : T.index x ≠ T.label k := fun he => hk (T.unique (hj.trans he).symm)
      rw [T.entry w x k,ite_eq_right hn,zero_mul]
    · simp
  push Not at hx
  obtain ⟨i,hi⟩ := hx
  have hz : product w x = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (hs i _ hi)
  simp only [T.entry,hz,ite_self,zero_mul,Finset.sum_const_zero]

theorem expand_pair (hs : ∀ i x, x ∉ K i → w i x = 0)
    (F : (Fin m → Site) → (Fin m → Site) → ℝ) (x y : Position m) :
    (∑ j, ∑ k, (product (T.atom w j) x * product (T.atom w k) y) *
      F (T.label j) (T.label k)) =
      (product w x * product w y) * F (T.index x) (T.index y) := by
  simp only [mul_assoc,← Finset.mul_sum]
  have hex (j : Fin T.n) := T.expand hs (F (T.label j)) y
  simp_rw [hex]
  have ht := T.expand hs (fun l => product w y * F l (T.index y)) x
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Quadrature.Grid
