module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Signal.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Signal.Tail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Separate the price of a small observer from the loss at a shrinking clearance. The small scale threshold is independent of the clearance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Accuracy

open Set Metric Filter
open Refined.Cell (envelope)
open Refined.Surface (State)
open Refined.Transverse (Circles)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open Cap.Window (Measurement)
open Cap.Reservoir (Charts)
open Cap.Pass (coefficient)
open Section (charge)
open Refined.Dyadic (step)
open scoped Topology InnerProductSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {y Ω : H}
    {B : VonNeumannAlgebra H} {U : Motion H}
    {K : Submodule ℂ H} {s a b r u C q l A R t γ κ : ℝ}
    {N S T E : Set ℂ} {p : ℂ} {n j m : ℕ}

theorem scale (hA : 0 ≤ A) (hq : 1 < q) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ l : ℝ, 0 < l →
      ∀ r : ℝ, 0 ≤ r →
      coefficient A s * (r * ((100/l)*s)^q) ≤ r * Dyadic.cost (C*(1/l)^q) γ s := by
  obtain ⟨C,γ,hC,hγ,he⟩ := Reservoir.power hA hq one_pos
  refine ⟨C,γ,hC,hγ,?_⟩
  filter_upwards [self_mem_nhdsWithin,he] with s hs hv l hl r hr
  change 0 < s at hs
  have hh := hv (r*(1/l)^q) (by positivity)
  rw [show 100/l*s = 1/l*(100/1*s) by ring,Real.mul_rpow (by positivity) (by positivity)]
  unfold Dyadic.cost at hh ⊢
  convert hh using 1 <;> ring

theorem finer (ht : 0 < t) (hm : j+7 ≤ m) : 100*step t m ≤ step t j := by
  have ha : step t m ≤ step t (j+7) :=
    div_le_div_of_nonneg_left ht.le (by positivity) (pow_le_pow_right₀ one_le_two hm)
  have he : step t (j+7) = step t j / (2:ℝ)^7 := by rw [step,step,pow_add,div_div]
  linarith only [he,ha,Dyadic.pos ht j]

variable [TopologicalSpace.SeparableSpace H] [K.HasOrthogonalProjection]

theorem uniform (f : Charts M Ω U K q) (d : Read.Dyadic.Detects M Ω)
    (n : ℕ) (hR : 12 ≤ R) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
      ∀ {l : ℝ} {B : VonNeumannAlgebra H} {E : Set ℂ}, 100*s ≤ l →
      (∀ p ∈ closure E, M (ball p l) ≤ B) → E.Nonempty →
      ∀ (u : Cyclic B Ω) (v : Cyclic B.commutant Ω), conjugate U B = B → Nest.Reduces u v K →
      ∀ {β : Type} [Fintype β] {x z : β → H} (c : β → ℝ),
      (∀ i, Quarter.Pairs u v (x i) (z i) 1) → (∀ i, ‖x i‖ = 1) → (∀ i, z i ∈ K) →
      ∀ N S T, Dyadic.Small n s R N S T → N ∪ S ∪ T ⊆ closure E →
        |∑ i, c i * charge M (x i) Ω N S T| ≤
          ‖Scalar.center Ω U (Signal.total c z)‖ * Dyadic.cost (C*(1/l)^q) γ s := by
  obtain ⟨A,hA,hg⟩ := Piece.growth f.seamless d n hR
  obtain ⟨C,γ,hC,hγ,hp⟩ := scale hA f.lower
  refine ⟨C,γ,hC,hγ,?_⟩
  filter_upwards [self_mem_nhdsWithin,hp,hg] with s hs hh h₁ l B E hsl hw he
    u v hb hk β inst x z c hy hx hz N S T g hT
  change 0 < s at hs
  have hl : 0 < l := lt_of_lt_of_le (by positivity) hsl
  have hm : ∃ p ∈ closure E, ∀ z ∈ N ∪ S ∪ T, dist z p ≤ 40*s := by
    rcases (N ∪ S ∪ T).eq_empty_or_nonempty with he' | ⟨p,hm⟩
    · exact ⟨_,subset_closure he.choose_spec,by simp [he']⟩
    exact ⟨p,hT hm,fun z hz => g.size z hz p hm⟩
  obtain ⟨p,hp',h₂⟩ := hm
  exact (Signal.bound f u v hb hk hl (hw _ hp') hA g hs hsl h₂
    (h₁ _ _ _ g _ h₂) c hy hx hz).trans (hh _ hl _ (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Accuracy
end
