module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Signal.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Signal.Rate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A summable price independent of the number of states and weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Signal

open Set Metric Filter
open Refined.Cell (tile index Resolves algebra envelope wide sheets Fine)
open Refined.Refinement (Ignores joined combined joined_fine)
open Refined.Surface (State)
open Refined.Transverse (Circles)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open Cap.Window (Measurement)
open scoped Topology InnerProductSpace

variable {β ι κ : Type} [Fintype β] [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
    {E T V : Set ℂ} {D : ι → Set ℂ} {L : κ → Set ℂ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {x z : β → H} {c : β → ℝ}
    {y Ω : H} {s a b r u C : ℝ} {B : VonNeumannAlgebra H} {U : Motion H}
    {f : β → Finset (Finset ι) → ℝ} {g : β → Finset (Finset κ) → ℝ}

open Cap.Reservoir (Charts)
open Cap.Pass (coefficient)
open Section (charge)
open Refined.Dyadic (step)
variable {K : Submodule ℂ H} {q l A R t : ℝ} {N S : Set ℂ} {p : ℂ} {n : ℕ}
    {w : H}

variable [TopologicalSpace.SeparableSpace H] [K.HasOrthogonalProjection]

theorem uniform (f : Charts M Ω U K q) (h : Window.Room M E B)
    (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (hb : conjugate U B = B)
    (hk : Nest.Reduces u v K) (he : E.Nonempty) (d : Read.Dyadic.Detects M Ω) (n : ℕ) (hR : 12 ≤ R) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
      ∀ {β : Type} [Fintype β] {x z : β → H} (c : β → ℝ),
      (∀ i, Quarter.Pairs u v (x i) (z i) 1) → (∀ i, ‖x i‖ = 1) → (∀ i, z i ∈ K) →
      ∀ N S T, Dyadic.Small n s R N S T → N ∪ S ∪ T ⊆ closure E →
        |∑ i, c i * charge M (x i) Ω N S T| ≤ ‖Scalar.center Ω U (total c z)‖ * Dyadic.cost C γ s := by
  obtain ⟨l,hw,hl⟩ := (h.balls.and self_mem_nhdsWithin).exists
  change 0 < l at hl
  obtain ⟨A,hA,hg⟩ := Piece.growth f.seamless d n hR
  obtain ⟨C,γ,hC,hγ,hp⟩ := Reservoir.power hA f.lower hl
  refine ⟨C,γ,hC,hγ,?_⟩
  filter_upwards [self_mem_nhdsWithin,hp,hg,(eventually_lt_nhds
    (show 0 < l/100 by positivity)).filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))]
    with s hs hh h₁ hs' β inst x z c hy hx hz N S T g hT
  change 0 < s at hs
  have hm : ∃ p ∈ closure E, ∀ z ∈ N ∪ S ∪ T, dist z p ≤ 40*s := by
    rcases (N ∪ S ∪ T).eq_empty_or_nonempty with he' | ⟨p,hm⟩
    · exact ⟨_,subset_closure he.choose_spec,by simp [he']⟩
    exact ⟨p,hT hm,fun z hz => g.size z hz p hm⟩
  obtain ⟨p,hp',h₂⟩ := hm
  exact (bound f u v hb hk hl (hw _ hp') hA g hs (by linarith only [hs']) h₂
    (h₁ _ _ _ g _ h₂) c hy hx hz).trans (hh _ (norm_nonneg _))

theorem schedule (f : Charts M Ω U K q)
    {u₀ : ℝ} (a : Window.Room M T B) (u : Cyclic B Ω) (v : Cyclic B.commutant Ω)
    (hb : conjugate U B = B) (hK : Nest.Reduces u v K) (he : T.Nonempty) (g : Read.Dyadic.Detects M Ω)
    (ht : 0 < t) (hk : u₀ ∈ Ioo (1:ℝ) 2) (h : Select.Aligned u₀ t E) :
    ∃ d : ℕ → ℝ, Summable (fun n => d n / min (step t n) (step t (n+1))) ∧
      ∀ᶠ N in atTop, (∀ p ∈ T, M (ball p (2*(step t N/8))) ≤ B) ∧
        ∀ {β : Type} [Fintype β] {x z : β → H} (c : β → ℝ),
          (∀ i, Quarter.Pairs u v (x i) (z i) 1) → (∀ i, ‖x i‖ = 1) → (∀ i, z i ∈ K) →
          step t N ≤ 2*step t (N+1) ∧ step t (N+1) ≤ 2*step t N ∧
          0 ≤ ‖Scalar.center Ω U (total c z)‖ * d N ∧
          Rate c M x Ω (envelope u₀) E T (step t N) (step t (N+1))
            (‖Scalar.center Ω U (total c z)‖ * d N) := by
  obtain ⟨J,hJ,hj⟩ := h
  obtain ⟨R,hR,hr⟩ := Dyadic.bounded J
  obtain ⟨C,γ,hc,hγ,hh⟩ := uniform f a u v hb hK he g (J.card+36) hR
  have hu := (Dyadic.tends ht).comp (tendsto_add_atTop_nat 1)
  have hw := Dyadic.summable ht hγ C
  refine ⟨fun n => Dyadic.cost C γ (step t (n+1)),hw,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 (((hj.and (hu.eventually hh)).and (hu.eventually
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)))).and (Reservoir.room a ht))
  filter_upwards [eventually_ge_atTop N] with n hn
  refine ⟨(hN n hn).2,?_⟩
  intro β inst x z c hy hx hz
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,_⟩ := hN n hn
  have hs := Dyadic.pos ht (n+1)
  have hi : step t n = 2*step t (n+1) := by rw [Dyadic.half]; ring
  rw [hi]
  refine ⟨le_rfl,by linarith only [hs],by unfold Dyadic.cost; positivity,?_⟩
  exact fun _ _ _ hcut => h₂ c hy hx hz _ _ _ (Dyadic.small hJ hk h₁ hs (le_of_lt h₃) hR hr hcut)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Signal
end
