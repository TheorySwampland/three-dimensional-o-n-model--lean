module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Sphere.Probe
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

/-! Reflection Cauchy inequality for one local observable and any finite
magnetic combination. Only the first observable needs a bound on the
reflected square. The other square converges to the full Gram form. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Sphere

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial
open scoped Topology InnerProductSpace ContDiff

open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open NonGaussian
open QFTInfra.LatticeMaximalCorrelation (axisReflection Normal IsLocalL2)

variable {ρ Δ p : ℝ} {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {c : Part} {n : ℕ → ℕ} {Z : Gap.Local c n} {m : ℕ}
    {ι : Type} [Fintype ι] {X : Observable} {t : ℤ}

private theorem localL2 (ν : ProbabilityMeasure (SpinConfiguration 2))
    {A : Set Site} (hX : IsBoundedObservable X) (hA : DependsOn X A) :
    IsLocalL2 ν.toMeasure A X := by
  obtain ⟨C, hC⟩ := hX.2
  exact ⟨hX.1, MemLp.of_bound hX.1.aestronglyMeasurable C
    (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hC σ)), hA⟩

theorem Below.cauchy (hx : Below t X) (hν : IsFreeBoundaryState betaChi ν)
    {Y : Observable} (hy : IsBoundedObservable Y)
    (hb : ∃ A : Set Site, A.Finite ∧ A ⊆ {x | t ≤ 2*x 0} ∧ DependsOn Y A)
    {S : ℝ} (hs : mirrorSquare ν t X ≤ S) :
    Gap.pairing ν X Y ^ 2 ≤ S * mirrorSquare ν t Y := by
  obtain ⟨hX, A, hA, hal, hax⟩ := hx
  obtain ⟨B, hB, hbr, hby⟩ := hb
  have hr := (Threshold.reflected hν).1
  have hi := localL2 ν hy hby
  have hh := Dipole.Reflection.scalar_sq_le hr (Normal.axis 0) (le_refl t) hA hal hB hbr
    (localL2 ν hX hax) hi
  have hp := Dipole.Reflection.scalar_nonneg hr (Normal.axis 0) (k := t) hB (.inr hbr) hi
  rw [Normal.axis_mirror] at hh hp
  exact hh.trans (mul_le_mul_of_nonneg_right hs hp)

/-- Arity-independent reflection estimate for all signed magnetic probes.
The sequence of inner observables can depend on the radius and carry
additional insertions. -/
theorem plane_cauchy_of_limit (hν : IsFreeBoundaryState betaChi ν)
    (hm : ∀ m, HasSpinKernelLimit ν z K m) (hn : Tendsto n atTop atTop) (hρ : 0 < ρ)
    {X : ℕ → Observable} {S : ℝ} {f : PlaneWord ρ → ℝ}
    (hx : ∀ᶠ j in atTop, Below (level ρ (n j)) (X j))
    (hs : ∀ᶠ j in atTop, mirrorSquare ν (level ρ (n j)) (X j) ≤ S)
    (hlim : ∀ u : PlaneWord ρ,
      Tendsto (fun j => Gap.pairing ν (X j) (sample z (n j) u)) atTop (𝓝 (f u)))
    (a : ι → PlaneWord ρ) (w : ι → ℝ) :
    |∑ i, w i * f (a i)| ^ 2 ≤ S * (∑ i, ∑ j, w i * w j * planePair K ρ (a i) (a j)) := by
  have hl := tendsto_finsetSum Finset.univ fun i _ => (hlim (a i)).const_mul (w i)
  have hr := ((probe_square_limit hm hρ a w).comp hn).const_mul S
  rw [sq_abs]
  refine le_of_tendsto_of_tendsto (hl.pow 2) hr ?_
  filter_upwards [hx, hs, hn.eventually (probe_above hρ z a w)] with j hj hs' hh
  have he := hj.cauchy hν (probe_bounded z (n j) a w) hh hs'
  rw [probe_pairing ν hj.1] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Sphere
end
