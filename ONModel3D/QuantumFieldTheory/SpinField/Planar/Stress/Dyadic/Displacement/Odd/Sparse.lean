module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd.Grid

/-!
# The sparse average preserves central inversion parity
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Odd

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}
    {P : Parity}

open QFTInfra.LatticeMaximalCorrelation renaming translate → moveSpin

def sparse (d r : ℕ) (X : Observable) : Observable :=
  average (box d) (cell r) X

theorem sparse_apply (d r : ℕ) (X : Observable) (σ : SpinConfiguration 2) :
    sparse d r X σ = (count d)⁻¹ * ∑ u ∈ box d, shift (cell r u) X σ :=
  average_apply _ _ _ _

theorem sparse_odd (hX : Test r X P) (d : ℕ) (σ : SpinConfiguration 2) :
    sparse d r X (σ ∘ P.point) = -sparse d r X σ := by
  have he (u : Site) : shift (cell r u) X (σ ∘ P.point) =
      -(shift (cell r (P.point u)) X σ) := by
    change X (moveSpin _ _) = -X (moveSpin _ _)
    rw [← hX.odd]
    apply congrArg X
    funext x
    simp only [moveSpin, Function.comp_apply, cell, Parity.add, Parity.smul]
  have hmap (u : Site) (hu : u ∈ box d) : P.point u ∈ box d := P.mem hu
  have hsum : ∑ u ∈ box d, shift (cell r (P.point u)) X σ =
      ∑ u ∈ box d, shift (cell r u) X σ :=
    Finset.sum_bij' (fun u _ => P.point u) (fun u _ => P.point u) hmap hmap
      (fun _ _ => P.involutive _) (fun _ _ => P.involutive _) fun _ _ => rfl
  simp only [sparse_apply, he, Finset.sum_neg_distrib, hsum, mul_neg]

theorem Test.sparse (hX : Test r X P) (hν : IsFreeBoundaryState betaChi ν) (d : ℕ) :
    Test (width d * r) (sparse d r X) P := by
  have ha := average_support hν (hX.local ν) (S := box d) (f := cell r)
    (l := reach d r) fun _ hu => cell_inside r hu
  have hb := bounded_sum (S := box d) (F := fun u => shift (cell r u) X)
    fun _ _ => hX.bounded.translate _
  refine ⟨hb.smul _, (ha.enlarge (radius_bound d r)).dependsOn, ?_, sparse_odd hX d⟩
  intro O hO σ τ hστ
  simp only [sparse_apply]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun u _ => ?_)
  exact hX.invariant O hO (moveSpin (cell r u) σ) (moveSpin (cell r u) τ)
    fun x => hστ (cell r u + x)

theorem sparse_error (hν : IsFreeBoundaryState betaChi ν) (hX : Test r X P)
    {d : ℕ} (hr : 0 < r) (hs : 8 * (width d * r) ≤ s) :
    mirror ν (X - sparse d r X) s ≤
      (3 * rate * (reach d r) / s) * mirror ν X (s/2) := by
  have := radius_bound d r
  exact average_error hν (hX.local _) (by omega) (by omega) (by omega)
    ⟨0, origin_mem _⟩ fun _ hu => cell_inside r hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Odd
end
