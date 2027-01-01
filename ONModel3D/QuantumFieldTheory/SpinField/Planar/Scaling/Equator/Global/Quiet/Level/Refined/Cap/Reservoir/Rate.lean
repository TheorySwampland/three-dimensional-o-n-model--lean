module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Reservoir.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform cost over all preparations on the same fixed algebra.
Only the centered quarter norm depends on the preparation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Reservoir

open Set Metric Filter Real
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open Section (charge)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω : H} {U : Motion H}
    {K : Submodule ℂ H} {B : VonNeumannAlgebra H}
    {A R s q l : ℝ} {E : Set ℂ} {n : ℕ}

theorem power (_hA : 0 ≤ A) (hq : 1 < q) (hl : 0 < l) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ r : ℝ, 0 ≤ r →
    Pass.coefficient A s * (r * ((100/l)*s)^q) ≤ r * Dyadic.cost C γ s := by
  let γ := (q-1)/2
  have hg : 0 < γ := half_pos (sub_pos.mpr hq)
  let P := 162 * Cap.Projection.budget 31 * (100/l)^q
  have hp : 0 ≤ P := by
    have hb := Cap.Projection.budget_nonneg 31
    unfold P
    positivity
  refine ⟨P+1,γ,by positivity,hg,?_⟩
  filter_upwards [self_mem_nhdsWithin,(Decay.arm hg A).eventually_le_const zero_lt_one]
    with s hs he r hr
  change 0 < s at hs
  have ht : s^q = s^γ * s^γ * s := by
    rw [← rpow_add hs,← rpow_add_one hs.ne',show γ+γ+1=q by unfold γ; ring]
  have hb : P*((Piece.amount A s+8)*s^γ) ≤ P+1 :=
    (mul_le_of_le_one_right hp he).trans (le_add_of_nonneg_right zero_le_one)
  rw [Pass.coefficient,Real.mul_rpow (by positivity : 0 ≤ 100/l) hs.le,ht,Dyadic.cost]
  refine le_trans (b := r*(P*((Piece.amount A s+8)*s^γ)*s^γ*s)) ?_
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hb (by positivity)) hs.le) hr)
  unfold P
  exact le_of_eq (by ring)

variable [TopologicalSpace.SeparableSpace H]

theorem Charts.rate (f : Charts M Ω U K q) (h : Window.Room M E B)
    (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (hb : conjugate U B = B)
    (he : E.Nonempty) (d : Read.Dyadic.Detects M Ω) (n : ℕ) (hR : 12 ≤ R) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
      ∀ Y ∈ B.commutant, ‖Y Ω‖ = 1 → star Y (Y Ω) ∈ K →
      ∀ N S T, Dyadic.Small n s R N S T → N ∪ S ∪ T ⊆ closure E →
        |charge M (Y Ω) Ω N S T| ≤ ‖Gap.average u v U Y‖ * Dyadic.cost C γ s := by
  obtain ⟨l,hw,hl⟩ := (h.balls.and self_mem_nhdsWithin).exists
  change 0 < l at hl
  obtain ⟨A,hA,hg⟩ := Piece.growth f.seamless d n hR
  obtain ⟨C,γ,hC,hγ,hp⟩ := power hA f.lower hl
  refine ⟨C,γ,hC,hγ,?_⟩
  filter_upwards [self_mem_nhdsWithin,hp,hg,(eventually_lt_nhds
    (show 0 < l/100 by positivity)).filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))]
    with s hs hh h₁ hs' Y hy hx hz N S T g hT
  change 0 < s at hs
  have hm : ∃ p ∈ closure E, ∀ z ∈ N ∪ S ∪ T, dist z p ≤ 40*s := by
    rcases (N ∪ S ∪ T).eq_empty_or_nonempty with he' | ⟨p,hm⟩
    · exact ⟨_,subset_closure he.choose_spec,by simp [he']⟩
    exact ⟨p,hT hm,fun z hz => g.size z hz p hm⟩
  obtain ⟨p,hp',h₂⟩ := hm
  exact (f.bound u v hb hl (hw _ hp') hA g hs (by linarith only [hs']) h₂
    (h₁ _ _ _ g _ h₂) hy hx hz).trans (hh _ (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Reservoir
