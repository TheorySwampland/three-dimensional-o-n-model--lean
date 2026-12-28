module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Assembly.Real

/-! The three Taylor orders can be kept together up to the final
pairing, including when the last cutoff is not a power of two. -/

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

def allReadings (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))
    (Δ : ℝ) (hm : HasProducts μ) (ψ : RealTest) (M : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in U.region, ∑ j, ⟪measurement W H k hk (M t) Δ (U.a t) x μ ψ j,
    probe hm (U.f t) (U.g t) 0⟫

def layer (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))
    (Δ : ℝ) (μ : FieldLaw 2) (ψ : RealTest) (M : ℝ → ℝ)
    (t : ℝ) (n : ℕ) (j : Fin 3) (x : Point 2) : Space μ :=
  if n = U.depth t + 1 then
    measurement W H k hk (M t) Δ (U.a t) x μ ψ j -
      measurement W H k hk (2 ^ U.depth t) Δ (U.a t) x μ ψ j
  else increment W H k hk Δ (U.a t) x μ ψ n j

theorem sum_layer (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))
    (Δ : ℝ) (μ : FieldLaw 2) (ψ : RealTest) (M : ℝ → ℝ)
    (t : ℝ) (j : Fin 3) (x : Point 2) :
    (∑ n ∈ Finset.range (U.depth t + 2), U.layer W H k hk Δ μ ψ M t n j x) =
      measurement W H k hk (M t) Δ (U.a t) x μ ψ j := by
  rw [Finset.sum_range_succ]
  have hf :
      (∑ n ∈ Finset.range (U.depth t + 1), U.layer W H k hk Δ μ ψ M t n j x) =
        measurement W H k hk (2 ^ U.depth t) Δ (U.a t) x μ ψ j := by
    rw [← sum_increment]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp [layer, (Finset.mem_range.mp hn).ne]
  rw [hf]
  simp only [layer, ↓reduceIte]
  abel

theorem integral_layer (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))
    (Δ : ℝ) (hm : HasProducts μ) (ψ : RealTest) (M : ℝ → ℝ) (t : ℝ) :
    U.allReadings W H k hk Δ hm ψ M t =
      ∫ x in U.region, ∑ n ∈ Finset.range (U.depth t + 2), ∑ j,
        ⟪U.layer W H k hk Δ μ ψ M t n j x,probe hm (U.f t) (U.g t) 0⟫ := by
  unfold allReadings
  congr 1
  funext x
  conv_rhs => rw [Finset.sum_comm]
  simp only [← sum_inner, sum_layer]

theorem all_detector (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ N J K Δ)
    (hψ : HasCompactSupport ⇑ψ) (hc : UniformDecay W H k hk Δ μ)
    (hM : U.EndScale M)
    (hr : Tendsto (U.allReadings W H k hk Δ hm ψ M) (𝓝[>] 0) (𝓝 D)) :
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
    P := U.layer W H k hk Δ μ ψ M
    cost := U.bill p q
    C := C
    positive := hC
    windows := ?_
    small := U.small_end
    total := Eventually.of_forall fun t => (U.total_bill hp hp₀ hq hq₀ t).trans hTC
    local_reading := ?_
    response := hr.congr' (Eventually.of_forall (U.integral_layer W H k hk Δ hm ψ M)) }⟩
  · filter_upwards [hR] with t ht
    exact ⟨ht.1, ht.2.1, ht.2.2.1.trans hRC, ht.2.2.2.trans hRC⟩
  · filter_upwards [hM] with t ht n _ j x _
    by_cases hn : n = U.depth t + 1
    · subst n
      have ha : 0 < (U.a t).val := (U.a t).property
      have h₀ : (1:ℝ) ≤ 2 ^ U.depth t := one_le_pow₀ one_le_two
      have hi {L : ℝ} (hL : 1 ≤ L) := initial W H k hk (U.a t) x hL
        (Law.regular hν hS h) h.reconstruction h.dilation h.internal hs (U.f t) (U.g t) j
      obtain ⟨hy,he,_⟩ := hi (h₀.trans ht.1)
      obtain ⟨hz,hz',_⟩ := hi h₀
      have hb' : 0 ≤ 203 * (U.a t).val := by positivity
      have h₁ := Law.localSpace_mono μ x (mul_le_mul_of_nonneg_left ht.2 hb') hy
      have h₂ := Law.localSpace_mono μ x
        (mul_le_mul_of_nonneg_left (ht.1.trans ht.2) hb') hz
      simp only [layer, bill, ↓reduceIte]
      exact ⟨Submodule.sub_mem _ h₁ h₂, Law.symmetry_sub he hz',
        hv _ _ _ j _ ht.1 ht.2⟩
    · obtain ⟨hy,he,_⟩ := hl (U.a t) x (U.f t) (U.g t) n j
      simp only [layer, bill, hn, ↓reduceIte]
      exact ⟨hy,he,hb (U.a t) x n j⟩


end Schedule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net
end
