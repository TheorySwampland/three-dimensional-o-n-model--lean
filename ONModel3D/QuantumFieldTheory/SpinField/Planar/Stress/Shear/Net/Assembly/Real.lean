module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Assembly.Last
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain.Tail

/-! All scales of the leading affine reading, including a real
terminal cutoff, define a detector on the limiting magnetic law. -/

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

open Law.Gain (UniformDecay)
open Law.Sensor (initial)

namespace Schedule

variable (U : Schedule) {M : ℝ → ℝ}

theorem principal_detector (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ N J K Δ)
    (hψ : HasCompactSupport ⇑ψ) (hc : UniformDecay W H k hk Δ μ)
    (hM : U.EndScale M)
    (hr : Tendsto (U.principal W H k hk Δ hm ψ M) (𝓝[>] 0) (𝓝 D)) :
    Nonempty (Detector hm D) := by
  obtain ⟨p,hp,hp₀,hb⟩ := Law.Gain.cost hν hS h hψ hc.decay
  obtain ⟨q,hq,hq₀,hv⟩ := hc.tail hν hS h hψ
  obtain ⟨R,hR⟩ := U.windows
  let C := max 1 (max R ((∑' i, p i) + ∑' i, q i))
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hRC : R ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hTC : (∑' i, p i) + (∑' i, q i) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨_,_,hl⟩ := Law.initial hν hS h W H k hk ψ hψ
  obtain ⟨_,_,hs⟩ := Law.Taylor.smooth hψ
  refine ⟨{
    toSupport := U.toSupport
    f := U.f
    g := U.g
    active := fun t => Finset.range (U.depth t + 2)
    r := U.radiusAt
    P := U.term W H k hk Δ μ ψ M
    cost := U.bill p q
    C := C
    positive := hC
    windows := ?_
    small := U.small_end
    total := Eventually.of_forall fun t => (U.total_bill hp hp₀ hq hq₀ t).trans hTC
    local_reading := ?_
    response := hr.congr' (Eventually.of_forall (U.term_sum W H k hk Δ hm ψ M)) }⟩
  · filter_upwards [hR] with t ht
    exact ⟨ht.1, ht.2.1, ht.2.2.1.trans hRC, ht.2.2.2.trans hRC⟩
  · filter_upwards [hM] with t ht n _ j x _
    by_cases hj : j = 0
    · subst j
      by_cases hn : n = U.depth t + 1
      · subst n
        have ha : 0 < (U.a t).val := (U.a t).property
        have h₀ : (1:ℝ) ≤ 2 ^ U.depth t := one_le_pow₀ one_le_two
        have hi {L : ℝ} (hL : 1 ≤ L) := initial W H k hk (U.a t) x hL
          (Law.regular hν hS h) h.reconstruction h.dilation h.internal hs (U.f t) (U.g t) 0
        obtain ⟨hy,he,_⟩ := hi (h₀.trans ht.1)
        obtain ⟨hz,hz',_⟩ := hi h₀
        have hb' : 0 ≤ 203 * (U.a t).val := by positivity
        have h₁ := Law.localSpace_mono μ x (mul_le_mul_of_nonneg_left ht.2 hb') hy
        have h₂ := Law.localSpace_mono μ x
          (mul_le_mul_of_nonneg_left (ht.1.trans ht.2) hb') hz
        simp only [term, bill, ↓reduceIte]
        exact ⟨Submodule.sub_mem _ h₁ h₂, Law.symmetry_sub he hz',
          hv _ _ _ 0 _ ht.1 ht.2⟩
      · obtain ⟨hy,he,_⟩ := hl (U.a t) x (U.f t) (U.g t) n 0
        simp only [term, bill, hn, ↓reduceIte]
        exact ⟨hy,he,hb (U.a t) x n 0⟩
    · simp only [term, hj, ↓reduceIte, norm_zero, mul_zero]
      refine ⟨Submodule.zero_mem _, Symmetry.zero .., ?_⟩
      unfold bill
      split
      · exact hq₀ _
      · exact hp₀ _

end Schedule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net
end
