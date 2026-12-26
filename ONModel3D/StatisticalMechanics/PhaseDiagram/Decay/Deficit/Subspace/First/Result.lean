module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.First.Cost
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.First.Layer
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.First.Posterior
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.First.Far

/-! Order one in the correction of the mixed tensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Filter Finset Report Screen MeasureTheory Terminal

variable {N : ℕ+} {β A ε b B C : ℝ} {i j : Fin N} {ν : ProbabilityMeasure
    (SpinConfiguration N)} {R r k : ℕ} {p : ℤ} {M : Mesh A R r p ε}

def FirstUniform (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (P : Basis M k b) (B C : ℝ) : Prop :=
  ∀ {V : Type} {K d : ℕ} {T : Protocol V K} {q : V → SpinConfiguration N → ℝ},
    Signal q → d ≤ K → (∀ j : Fin K, j.val < d → Measurable[past N p] (q (T.site j))) →
    Outside T q ν.toMeasure ((r:ℝ)^(-B))
      fun ξ => ∀ l ≤ d, First i j ν P (current T q ν l ξ) C

/-- For every power B the posterior estimates hold simultaneously over time,
with one exceptional event. The order of the moment can be increased after
all the projection and scale choices. -/
theorem first_uniform (h : Setting β ν i j) (hf : FineCoarse i j ν) (hz : FineZero i j ν)
    (hl : FineLayer i j ν) (hA : 10 ≤ A) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ k₀ : ℕ, ∃ η₁ > (0:ℝ), ∀ η : ℝ, 0 < η → η ≤ η₁ → ∀ C₀ b : ℝ, ∀ k ≥ k₀, ∀ B : ℝ,
      ∃ C ≥ (0:ℝ), Along i j ν η C₀ fun R r =>
        ∀ {p : ℤ} {M : Mesh A R r p ε} (P : Basis M k b), FirstUniform i j ν P B C := by
  obtain ⟨α, hα, k₀, η₀, hη₀, h₀⟩ := layer_prediction h hl hA hε hε'
  obtain ⟨η₁, hη₁, h₁⟩ := far_prediction h hf hz
  refine ⟨k₀, min η₀ η₁, lt_min hη₀ hη₁, fun η hη hη' C₀ b k hk B => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 ((B+1)/(2*α)))
  have hn' : 1 ≤ n := by exact_mod_cast (le_of_max_le_left hn.le)
  obtain ⟨D, hD, hd⟩ := h₁ η hη (hη'.trans (min_le_right _ _)) C₀ A hA
  let C := D + max 0 (B+1)
  have hC : 0 ≤ C := add_nonneg hD (le_max_left _ _)
  have hh := h₀ η hη (hη'.trans (min_le_left _ _)) C₀ b k hk n hn'
  refine ⟨C, hC, ((hh.both hd).both (Along.order (layer_count hα))).mono ?_⟩
  rintro R r ⟨⟨h₂, h₃⟩, h₄⟩ p M P V K d T q hq hdk hp
  have hQ := signal_bound i j ν R
  have hX (x) := (hQ x).sub (P.projected_bounded hQ x)
  have hr := M.scales.r_pos
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have hu (m) := (h₂ P m).outside hn' (by positivity : 0 < (r:ℝ)^(-α))
    (first_cost hr (le_of_max_le_right hn.le) hα) hq hdk hp hX
  have hv := (h₃ M).outside le_rfl (by positivity : 0 < (r:ℝ)^C)
    (far_cost hr D B) hq hdk hp hQ
  have ha := Outside.uniform (s := univ) (hq.regular ν.toMeasure) (fun m _ => hu m)
  refine (ha.both hv (hq.regular _)).mono ?_ fun ξ hξ l hl => P.first h
    (expectation_cond (hq.regular _)) hC (h₄ M).2
    (fun m => hξ.1 m (mem_univ m) l hl) (hξ.2 l hl)
  rw [card_univ, Fintype.card_fin, ← add_one_mul]
  refine (mul_le_mul_of_nonneg_right (h₄ M).1 (by positivity)).trans_eq ?_
  rw [mul_comm, ← Real.rpow_add_one hr'.ne', sub_add_cancel]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
