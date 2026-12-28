module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Orbit

/-! Recover the single site sum from the expanded lattice reading. This
identity includes the full magnetic product and its cell factors. Integrability
of the true projected observable suffices for all finite interchanges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open ContactGrid
open scoped Topology
open NonGaussian


variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {X : Observable} {n : ℕ} {u : Test} {p : Part}

def orbitLinear (p : Part) (X : Observable) : Tensor →ₗ[ℝ] Observable where
  toFun A := orbitSum A p X
  map_add' A D := by
    funext σ
    rw [orbitSum, Pi.add_apply, orbitSum, orbitSum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases p <;> simp only [orbitWeight, Matrix.add_apply] <;> ring
  map_smul' r A := by
    funext σ
    rw [orbitSum, Pi.smul_apply, orbitSum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases p <;> simp only [orbitWeight, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring

theorem orbit_pair (p : Part) (X : Observable) {A : Tensor} (ha : A.IsSymm) :
    orbitSum A p X = ∑ t : Index, (A t.1 t.2 / 2) • orbitSum (Insertion.pair t) p X := by
  calc
    _ = orbitLinear p X (∑ t : Index, (A t.1 t.2 / 2) • Insertion.pair t) :=
      congrArg (orbitLinear p X) (Insertion.sum_pair A ha).symm
    _ = _ := by simp only [map_sum, map_smul]; rfl

/-- The tensor at the center sees the two original magnetic windows. -/
def magnetic (S : LatticeFamily) (z : Spacing → Spacing) (b : Spacing)
    (u : Test) (σ : SpinConfiguration 2) : ℝ := ∏ i, (z b).val * S b σ (u.magnetic i)

def site (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (z : Spacing → Spacing) (n : ℕ) (u : Test) (p : Part) (X : Observable) (x : Site) : ℝ :=
  let b := mesh n
  b.val ^ 3 * ∫ σ, orbitSum (u.window p (position b x)) p X
    (QFTInfra.Lattice.MaximalCorrelation.translate x σ) * magnetic S z b u σ ∂ν.toMeasure

private theorem orbit_zero (p : Part) (X : Observable) : orbitSum 0 p X = 0 :=
  (orbitLinear p X).map_zero

theorem summable_site (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (z : Spacing → Spacing) (n : ℕ) (u : Test) (p : Part) (X : Observable) :
    Summable (site ν S z n u p X) := by
  classical
  have hf := finite_position_support (mesh n) (u.isWindow p).1
  refine summable_of_ne_finset_zero (s := hf.toFinset) fun x hx => ?_
  have hz : u.window p (position (mesh n) x) = 0 :=
    by_contra fun hn => hx (hf.mem_toFinset.mpr hn)
  simp [site, hz, orbit_zero]

def leg (z : Spacing → Spacing) (b : Spacing) (p : Part) (X : Observable)
    (x : Site) (l : Colors) (t : Index) (y : Fin 2 → Site) : Observable :=
  fun σ => orbitSum (Insertion.pair t) p X (QFTInfra.Lattice.MaximalCorrelation.translate x σ) *
    spinWord z b l y σ

theorem leg_integrable (hν : IsFreeBoundaryState betaChi ν) (hX : Integrable X ν.toMeasure)
    (z : Spacing → Spacing) (b : Spacing) (p : Part)
    (x : Site) (l : Colors) (t : Index) (y : Fin 2 → Site) :
    Integrable (leg z b p X x l t y) ν.toMeasure := by
  unfold leg
  simp only [orbitSum, Finset.sum_mul, mul_assoc]
  refine integrable_finsetSum _ fun k _ => ?_
  have h := (orientation_integrable hν hX (Fin.cons x y) k z b l).const_mul
    (orbitWeight (Insertion.pair t) p k)
  simpa only [Fin.cons_zero, Fin.tail_cons, orientation] using! h

theorem leg_integral (ν : ProbabilityMeasure (SpinConfiguration 2))
    (z : Spacing → Spacing) (b : Spacing) (p : Part) (X : Observable)
    (x : Site) (l : Colors) (t : Index) (y : Fin 2 → Site) :
    (∫ σ, leg z b p X x l t y σ ∂ν.toMeasure) =
      wordAt ν z b l (orbitSum (Insertion.pair t) p X) (Fin.cons x y) := by
  simp only [wordAt, Fin.cons_zero, Fin.tail_cons, leg]

private theorem center_expansion (hS : IsRawField S)
    (z : Spacing → Spacing) (p : Part) (X : Observable)
    {b : Spacing} {Y : Fin 2 → Finset Site}
    (hy : ∀ i y, y ∉ Y i → u.magnetic i (position b y) = 0)
    (x : Site) (σ : SpinConfiguration 2) :
    b.val ^ 3 * (orbitSum (u.window p (position b x)) p X
      (QFTInfra.Lattice.MaximalCorrelation.translate x σ) * magnetic S z b u σ) =
      ∑ l : Colors, ∑ t : Index, ∑ y ∈ Fintype.piFinset Y,
        term b u.magnetic (u.window p) (fun _ => 1) l t x y * leg z b p X x l t y σ := by
  rw [magnetic, raw_product hS z hy σ, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [orbit_pair _ _ ((u.isWindow p).2.1 _), Finset.sum_apply, Finset.sum_mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, term, testWeight, Function.comp_apply,
    Fin.cons_zero, Fin.cons_succ, leg, pow_succ]
  ring

theorem measured_eq_tsum (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hX : Integrable X ν.toMeasure) (z : Spacing → Spacing) (n : ℕ) (u : Test) (p : Part) :
    measured ν z n u p X = ∑' x, site ν S z n u p X x := by
  classical
  let s := (finite_position_support (mesh n) (u.isWindow p).1).toFinset
  let Y := fun i => (finite_position_support (mesh n) (u.compact_magnetic i)).toFinset
  have hx (x : Site) (h : x ∉ s) : u.window p (position (mesh n) x) = 0 :=
    by_contra fun hn => h ((finite_position_support (mesh n) (u.isWindow p).1).mem_toFinset.mpr hn)
  have hy (i y) (h : y ∉ Y i) : u.magnetic i (position (mesh n) y) = 0 :=
    by_contra fun hn => h ((finite_position_support (mesh n) (u.compact_magnetic i)).mem_toFinset.mpr hn)
  simp only [measured, test, gridSum_term hx hy]
  simp_rw [Finset.sum_comm (t := s)]
  rw [tsum_eq_sum (s := s)]
  · refine Finset.sum_congr rfl fun x _ => ?_
    have hh (l t y) := (leg_integrable hν hX z (mesh n) p x l t y).const_mul
      (term (mesh n) u.magnetic (u.window p) (fun _ => 1) l t x y)
    change _ = (mesh n).val ^ 3 * ∫ σ, orbitSum (u.window p (position (mesh n) x)) p X
      (QFTInfra.Lattice.MaximalCorrelation.translate x σ) * magnetic S z (mesh n) u σ ∂ν.toMeasure
    rw [← integral_const_mul]
    simp only [center_expansion hS z p X hy]
    rw [integral_finsetSum _ (fun l _ => integrable_finsetSum _ fun t _ =>
      integrable_finsetSum _ fun y _ => hh l t y)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_finsetSum _ (fun t _ => integrable_finsetSum _ fun y _ => hh l t y)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [integral_finsetSum _ (fun y _ => hh l t y)]
    simp only [integral_const_mul, leg_integral]
  · intro x h
    simp only [site, hx _ h, orbit_zero, Pi.zero_apply, zero_mul, integral_zero, mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response
end
