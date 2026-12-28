module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Assembly.Basic

/-! Sum over the active cutoff scales before integrating. This uses
only pointwise finite sums and never assumes that the individual
scale contributions are integrable as functions of the center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net

open Critical NonGaussian QFTInfra.Foundation MeasureTheory Filter
open Critical.Interaction hiding radius
open scoped Topology RealInnerProductSpace

open Scaling Scaling.Collision Fixed.Construction Fixed.Construction.Mesh
open Law.Sensor (measurement increment sum_increment)
open QFTInfra.WightmanAxiom (JointDistribution)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {N : MomentFamily 2}
    {J : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ D : ℝ}
    {W : Grid.Window} {H : Grid.Marks} {k : ℕ} {hk : 1 ≤ (k:ℝ)}
    {ψ : RealTest} {hm : HasProducts μ}

theorem Symmetry.zero (hm : HasProducts μ) (x : Point 2) (f g : RealTest) (j : Fin 3) :
    Symmetry hm x f g j 0 := by
  constructor <;> simp

def Schedule.partialReading (U : Schedule) (W : Grid.Window) (H : Grid.Marks)
    (k : ℕ) (hk : 1 ≤ (k:ℝ)) (Δ : ℝ) (hm : HasProducts μ)
    (ψ : RealTest) (A : Finset (Fin 3)) (t : ℝ) : ℝ :=
  ∫ x in U.region, ∑ j ∈ A, ⟪measurement W H k hk (2 ^ U.depth t) Δ (U.a t) x μ ψ j,
    probe hm (U.f t) (U.g t) 0⟫

theorem Schedule.partial_detector (U : Schedule)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ N J K Δ)
    (hψ : HasCompactSupport ⇑ψ) (hc : SummableCost W H k hk Δ μ ψ)
    {A : Finset (Fin 3)}
    (hr : Tendsto (U.partialReading W H k hk Δ hm ψ A) (𝓝[>] 0) (𝓝 D)) :
    Nonempty (Detector hm D) := by
  obtain ⟨p,hp,hp₀,hb⟩ := hc
  obtain ⟨R,hR⟩ := U.windows
  let C := max 1 (max R (∑' i, p i))
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hRC : R ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hTC : (∑' i, p i) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨_,_,hl⟩ := Law.initial hν hS h W H k hk ψ hψ
  refine ⟨{
    toSupport := U.toSupport
    f := U.f
    g := U.g
    active := fun t => Finset.range (U.depth t + 1)
    r := U.radiusAt
    P := fun t n j x => if j ∈ A then increment W H k hk Δ (U.a t) x μ ψ n j else 0
    cost := fun _ => p
    C := C
    positive := hC
    windows := ?_
    small := U.small_radius
    total := ?_
    local_reading := ?_
    response := ?_ }⟩
  · filter_upwards [hR] with t ht
    exact ⟨ht.1, ht.2.1, ht.2.2.1.trans hRC, ht.2.2.2.trans hRC⟩
  · exact Eventually.of_forall fun _ => (hp.sum_le_tsum _ (fun i _ => hp₀ i)).trans hTC
  · refine Eventually.of_forall fun t n _ j x _ => ?_
    obtain ⟨hs,hs',_⟩ := hl (U.a t) x (U.f t) (U.g t) n j
    by_cases hj : j ∈ A
    · simp only [ite_eq_left hj]
      exact ⟨hs,hs',hb (U.a t) x n j⟩
    · simp only [ite_eq_right hj,norm_zero,mul_zero]
      exact ⟨Submodule.zero_mem _,Symmetry.zero ..,hp₀ n⟩
  · refine hr.congr' (Eventually.of_forall fun t => ?_)
    unfold partialReading
    congr 1
    funext x
    conv_rhs => rw [Finset.sum_comm]
    simp only [← sum_inner]
    rw [← Finset.sum_subset (Finset.subset_univ A)]
    · congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [ite_eq_left hj, sum_increment]
    · intro j _ hj
      simp [hj]

theorem Schedule.detector (U : Schedule)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ N J K Δ)
    (hψ : HasCompactSupport ⇑ψ) (hc : SummableCost W H k hk Δ μ ψ)
    (hr : Tendsto (U.observation W H k hk Δ hm ψ) (𝓝[>] 0) (𝓝 D)) :
    Nonempty (Detector hm D) :=
  U.partial_detector hν hS h hψ hc (A := Finset.univ) hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net
end
