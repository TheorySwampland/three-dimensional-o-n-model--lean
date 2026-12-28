module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Sweep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Passive.Pair

/-!
# A magnetically invisible tensor surrounding the measured stress

The magnetic legs carry actual shrinking representatives. The physical
sweep transfers their action to the lattice stress, with the same exterior
label and the same tensor entering the charge.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_vanishing)
open Shell.Visitor (Schedule physical width Compatible)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C : ℝ}
    {n : ℕ → ℕ} {R : ℕ → ℕ+} {m : ℕ} {u t : ℝ} {q : Fin 3 × Fin 3}

open Sweep (Face OnPairs)
open WardFlux.Single (Killing)

variable {ι : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {σ : Fin 2 → ι} {κ τ : Face → ι} {y : ι} {θ : ι → ι}
    {V : Point 2 → Point 2} {g : Point 2 → ℝ}

theorem Matched.passive (hm : Matched ν z Δ B n R)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hs : Schedule Δ B z (mesh ∘ n) R C)
    (hj : PointSource.Joint ν Y H)
    (hσ : ∀ c, (Y (σ c)).X = (PointSource.spin z n c).X)
    (hτ : ∀ q, (Y (τ q)).X = (PointSource.stress hn hs (Insertion.pair q)).X)
    (hθ : ∀ a j, (Y (θ a)).X j = Tower.flip ((Y a).X j))
    (hd : ∀ c, (Y (κ c)).Degree 3)
    (hi : ∀ c, (Y (κ c)).Invisible ν (magneticTests z)) (he : Empty H κ)
    (hV : ContDiff ℝ ∞ V) (hK : Killing V) (hv : ∀ t : ℝ, 0 < t → ∀ x, V (t • x) = t • V x)
    (hg : Isolates ![0,axis 2] 0 g) (q : Face) (y : ι) :
    ∃ P : Class.Sweep ν z Δ B (Y y), charge H κ ![τ q,y] ![0,axis 2] V g = P.value := by
  have hp : OnPairs ν z Δ Y H κ σ y V := by
    intro c u v hx f hf hc hu hv' hw
    exact Class.Spin.Passive.pair hν hS h ht hn hj hσ hθ hd hi he hV hK hv
      hx hf hc hu hv' hw c c y
  exact hm.sweep hν hS h ht hn hs hj hσ hτ hd he hV hK hv hp hg q

/-- The passive torque vanishes, including when the exterior insertion
is another cubic label of the invisible tensor. -/
theorem Matched.passive_zero (hm : Matched ν z Δ B n R)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hs : Schedule Δ B z (mesh ∘ n) R C)
    (hj : PointSource.Joint ν Y H)
    (hσ : ∀ c, (Y (σ c)).X = (PointSource.spin z n c).X)
    (hτ : ∀ q, (Y (τ q)).X = (PointSource.stress hn hs (Insertion.pair q)).X)
    (hθ : ∀ a j, (Y (θ a)).X j = Tower.flip ((Y a).X j))
    (hd : ∀ c, (Y (κ c)).Degree 3)
    (hi : ∀ c, (Y (κ c)).Invisible ν (magneticTests z)) (he : Empty H κ)
    (hV : ContDiff ℝ ∞ V) (hK : Killing V) (hv : ∀ t : ℝ, 0 < t → ∀ x, V (t • x) = t • V x)
    (hg : Isolates ![0,axis 2] 0 g) (q : Face) (y : ι)
    (hy : (Y y).Degree 3) {a : ℝ}
    (h₀ : LowerVacuum ν (magneticTests z)) (h₄ : Fourth ν a) (ha : 2 < a) :
    charge H κ ![τ q,y] ![0,axis 2] V g = 0 := by
  obtain ⟨P,hP⟩ := hm.passive hν hS h ht hn hs hj hσ hτ hθ hd hi he hV hK hv hg q y
  exact hP.trans (P.zero hν hS h ht hn hy h₀ h₄ ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic
end
