module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Current.Bounds
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Mask.Time

/-! The two individual changes control all unfoldings of the low cumulants
on the live slots, leaving half of the allowance for the last sweep. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live

open MeasureTheory Matrix Finset Ladder Report
open Schatten (norm)
open scoped Classical

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {R K m : ℕ} {s w c cost σ δ : ℝ}

section Rebase

variable {V : Type} [Fintype V] [DecidableEq V] (F : Low.Flow V K)
  (Z : V → V → ℝ) (U : V → V → V → ℝ) (e : V → ℕ) (I : V → Prop)

theorem rebase_two : Low.changeTwo (F.rebase Z U) e I = Low.changeTwo F e I := by
  have h : (F.rebase Z U).frozenTwo e - Matrix.of ((F.rebase Z U).two 0) =
      F.frozenTwo e - Matrix.of (F.two 0) := by
    ext x y
    simp only [Matrix.sub_apply,Low.Flow.frozenTwo,Matrix.of_apply,Low.Flow.rebase,
      sub_self,zero_add,add_sub_cancel_right]
  rw [Low.changeTwo,h]
  rfl

theorem rebase_three : Low.changeThree (F.rebase Z U) e I = Low.changeThree F e I := by
  have h : (F.rebase Z U).frozenThree e - Low.initThree (F.rebase Z U) =
      F.frozenThree e - Low.initThree F := by
    ext x y
    simp only [Matrix.sub_apply,Low.Flow.frozenThree,Low.initThree,Matrix.of_apply,
      Low.Flow.rebase,sub_self,zero_add,add_sub_cancel_right]
  rw [Low.changeThree,h]
  rfl

end Rebase

theorem margin_price {a b d : ℝ} (ha : a ≤ 1)
    (hc : 4*σ+b ≤ 1/4) (hδ : 0 < δ) (I : Mark R)
    (hd : d ≤ a/100 * I.size^(δ/2)) : d + (4*σ+b) * I.size^δ ≤ I.size^(δ/2) / 2 := by
  have hu := Real.rpow_nonneg I.size_pos.le (δ/2)
  have h₁ := mul_le_mul hc (Real.rpow_le_rpow_of_exponent_ge I.size_pos I.size_le
    (show δ/2 ≤ δ by linarith)) (Real.rpow_nonneg I.size_pos.le _) (by norm_num : (0:ℝ) ≤ 1/4)
  linarith only [h₁,hd,hu,mul_le_mul_of_nonneg_right ha hu]

variable {P : Protocol ↥(slab s w R) K} {q Q : ↥(slab s w R) → SpinConfiguration N → ℝ}
  {ι : Type} {pass : ι → Record K → SpinConfiguration N → ℝ}
  {g : ℕ → Record K → SpinConfiguration N → ℝ}
  {step : ↥(slab s w R) × Fin m ≃ Fin K} {a b : ℝ}
  {start : ↥(slab s w R) → Fin m → ℕ} {γ : Fin K → ℝ} {k : ℕ} {ξ : Record K}

theorem Errors.cut {F : Low.Flow ↥(slab s w R) K} (h : Errors F i j ν δ σ) (hk : k ≤ F.τ) :
    Errors (F.cut k hk) i j ν δ σ := ⟨h.two,h.three⟩

theorem Static.cut_rebase {F : Low.Flow ↥(slab s w R) K} {Z U}
    (h : Static (F.rebase Z U) b) (hk : k ≤ F.τ) :
    Static ((F.cut k hk).rebase Z U) b := ⟨h.two,h.three⟩

theorem margin_of_changes (h : Keeping P q pass g) (hreg : Regular q ν.toMeasure)
    (hQ : ∀ x, Walk.Tame ν.toMeasure (Q x))
    (ht : ∀ x u, P.site (step (x,u)) = x) (ho : Cut.Ordered step Cut.slabHeight) (hm : 0 < m)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/32) (ha : a ≤ 1) (hb : 0 ≤ b)
    (hc : 4*σ+b ≤ 1/4) (hk : k < K) (S : Low.Stop (h.walk hreg)) (hS : k ≤ S.time ξ)
    (he : Errors (S.path hQ ξ) i j ν δ σ)
    (hz : Static ((S.path hQ ξ).rebase (pair i j ν R s w) (triple i j ν R s w)) b)
    (hd : ∀ I : Mark R, Low.changes (((S.path hQ ξ).cut k hS).rebase (pair i j ν R s w)
      (triple i j ν R s w)) γ P.site start (Low.finish step hm) (Lift.test (I.label s w)) ≤
        a/100 * I.size^(δ/2)) :
    Margin P m k (center P q ν.toMeasure (g K) k ξ) Q δ := by
  let F := (S.path hQ ξ).cut k hS
  let e := Low.finish step hm
  have hF : F.Symmetric := (Low.flow_symmetric _ _ _ (S.le ξ) hQ (S.good ξ)).cut hS
  have hE : Errors F i j ν δ σ := he.cut hS
  have hZ : Static (F.rebase (pair i j ν R s w) (triple i j ν R s w)) b :=
    hz.cut_rebase hS
  intro U hU r hr p I
  have hl (x) (hx : x ∈ U) : k ≤ e x := Low.le_finish ht ho hm hk (hU x hx)
  have h₁ := (Low.changes_le (hd (some I))).2.2.2
  rw [rebase_two,rebase_three] at h₁
  simp only [center_joint h hreg hQ]
  rcases hr with rfl | rfl
  · refine (window_two p U _ (F.frozenTwo e) ?_).trans ((hE.pair_bound hF hZ hb hδ' e
      (some I)).trans (margin_price ha hc hδ (some I) h₁.1))
    intro x hx y hy
    have hmin : min (min (e x) (e y)) F.τ = k :=
      min_eq_right (le_min (hl x hx) (hl y hy))
    rw [Low.Flow.frozenTwo,Matrix.of_apply,hmin]
    rfl
  · refine (window_three p U _ (F.frozenThree e) ?_).trans ((hE.triple_bound hF hZ hb hδ' e
      (some I)).trans (margin_price ha hc hδ (some I) h₁.2))
    intro x hx y hy z hz'
    have hmin : min (min (e x) (min (e y) (e z))) F.τ = k :=
      min_eq_right (le_min (hl x hx) (le_min (hl y hy) (hl z hz')))
    simp only [Low.Flow.frozenThree,Matrix.of_apply,hmin]
    simp only [F,Low.Flow.cut,Low.Stop.path,Low.flow_three,Low.thirdAt]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live
end
