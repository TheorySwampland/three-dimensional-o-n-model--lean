module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Map.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Map.Covariance

/-! # Realizing a continuum placement by an injective lattice transport -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology

namespace Transport

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a L δ ε : ℝ}
    {n : ℕ → ℕ} {A r m : ℕ} {F : Point 2 → Point 2} {φ : Point 2 → ℝ}

/-- The explicit rounding works at every sufficiently large fixed
magnification, with one lattice bound for all large radii. -/
theorem rounded_transport (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hn : Tendsto n atTop atTop)
    (hp : Placement K F φ) :
    ∀ᶠ a : ℝ in atTop, ∃ A : ℕ, Transport ν z n
      (fun k => placed F a (n k)) (fun k => multiplier φ Δ a (n k)) A := by
  obtain ⟨L,hL,hF⟩ := hp.bounds
  obtain ⟨B,hB⟩ := region_compact.exists_bound_of_continuousOn hp.continuous
  obtain ⟨D,hD⟩ := region_compact.exists_bound_of_continuousOn hp.weight
  filter_upwards [eventually_gt_atTop (2*L)] with a ha
  have ha' : 0 < a := (by positivity : 0 < 2 * L).trans ha
  obtain ⟨A,hA⟩ := exists_nat_gt (max 1 (max (1 + a * B) (max (a^Δ * D) (2 + a * L))))
  obtain ⟨h₀,hA⟩ := max_le_iff.mp hA.le
  obtain ⟨h₁,hA⟩ := max_le_iff.mp hA
  obtain ⟨h₂,h₃⟩ := max_le_iff.mp hA
  have ht := hn.eventually (eventually_gt_atTop 0)
  refine ⟨A,by exact_mod_cast h₀,?_,?_,?_,?_,?_⟩
  · exact ht.mono fun k hk =>
      placed_injective hk hL ha (fun x hx y hy => (hF x hx y hy).1)
  · exact ht.mono fun k hk => placed_inside hk ha' hB h₁
  · exact ht.mono fun k hk => multiplier_bound hk ha' hD h₂
  · exact ht.mono fun k hk =>
      placed_lipschitz hk ha' (fun x hx y hy => (hF x hx y hy).2) h₃
  · intro m l δ hδ ε hε
    exact hp.uniform h.primary ha' (spinKernelLimit_of_conformal hν hS h m) hn l hδ hε

/-- Two such statements can be intersected before choosing the common
magnification. The rounding error holds on the whole lattice. -/
theorem realize (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hn : Tendsto n atTop atTop)
    (hp : Placement K F φ) :
    ∀ᶠ a : ℝ in atTop, ∃ (f : ℕ → Site → Site) (w : ℕ → Site → ℝ) (A : ℕ),
      Transport ν z n f w A ∧
      (∀ k x, dist (position (mesh (n k)) (f k x)) (a • F (position (mesh (n k)) x)) ≤
        (mesh (n k)).val) ∧
      ∀ k x, w k x = a^Δ * φ (position (mesh (n k)) x) := by
  filter_upwards [rounded_transport hν hS h hn hp] with a ha
  obtain ⟨A,hA⟩ := ha
  exact ⟨_,_,A,hA,fun k => placed_dist F a (n k),fun _ _ => rfl⟩

end Transport

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
