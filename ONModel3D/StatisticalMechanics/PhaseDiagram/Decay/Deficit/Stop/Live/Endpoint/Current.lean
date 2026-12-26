module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Endpoint.Diff
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Start.Kernel

/-! Restore the current orders two and three after a last report on the face, onset/last.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Last

open MeasureTheory Matrix Finset Report Ladder Endpoint


open scoped Classical
open Schatten (norm)

variable {N : ℕ+} {μ : Measure (SpinConfiguration N)} [IsProbabilityMeasure μ] {s w : ℝ}
    {R K J m : ℕ} {P : Protocol ↥(slab s w R) K} {step : ↥(slab s w R) × Fin m ≃ Fin K}
    {q Q : ↥(slab s w R) → SpinConfiguration N → ℝ} {I : Type}
    {pass : I → Record K → SpinConfiguration N → ℝ} {g : ℕ → Record K → SpinConfiguration N → ℝ}
    {Y τ γ c C a δ : ℝ} {k : ℕ} {ξ : Record K} {f : ℕ → Record K → Prop}

theorem current (h : Keeping P q pass g) (hreg : Regular q μ)
    (hQ : ∀ x, Walk.Tame μ (Q x)) (Λ : Ladder.Insert.Scale ↥(slab s w R))
    (hF : Faces P q μ step R Y τ γ c C) (hY : 0 < Y) (hτ : τ ≤ 1) (hm : 2 ≤ m)
    (hsmall : Small R Y m) (hL : 3 < Λ.L) (hJ : 3 ≤ J) (ha : 0 ≤ a) (hr : Room a Λ.v)
    (hk : k < K) (hπ : ∀ j ≤ k, 1/2 ≤ P.cond q μ j (g K) ξ)
    (hlow : ∀ j ≤ k, Live.Margin P m j (center P q μ (g K) j ξ) Q δ)
    (hmat : ∀ j < k, (⟨h.walk hreg,Q,hQ,P.site,m,Λ⟩ : Control.Board μ s w R K J).inside
      f a δ j ξ) : Current P k (center P q μ (g K) k ξ) Q (δ/2) := by
  let U := {x | Ahead P k x}
  intro r hr' e W
  let X (t : ℕ) := unfold e (restricted (center P q μ (g K) t ξ) Q U e W)
  change norm 4 (X k) ≤ W.width^(δ/2)
  rcases before hF hm hk with hl | ⟨j,hj,hd,hl⟩
  · exact (hlow k le_rfl U hl r hr' e W).trans (half_le_self
      (Real.rpow_nonneg W.width_pos.le _))
  have hn : norm 4 (X j) ≤ W.width^(δ/2) / 2 :=
    hlow j hj.le U (fun x hx => (count_mono x (Nat.le_succ j.val)).trans_lt
      (hl x hx)) r hr' e W
  have hd' : k-j.val ≤ length R := hd.trans (Nat.add_le_add_right Slice.site_count 1)
  have hratio := comparison h hreg (hsmall.bound hY hτ hF) hj.le hk.le hd' hπ
  have he (t : ℕ) : X t = unfold e (restricted ((h.walk hreg).mean t ξ) Q U e W) := by
    unfold X restricted
    simp_rw [Live.center_joint h hreg hQ,Live.joint_eq]
  have hdiff : norm 4 (X k - X j) ≤ W.width^(δ/2) / 2 := by
    rw [he,he]
    exact norm_difference (B := ⟨h.walk hreg,Q,hQ,P.site,m,Λ⟩) (j := j) (U := U)
      hratio hL hJ ha (hmat j hj) hr hl (by omega) (by omega) e W
  have h₂ := Schatten.norm_add_le (by norm_num : (1:ℝ) < 4) (X k - X j) (X j)
  rw [sub_add_cancel] at h₂
  exact h₂.trans ((add_le_add hdiff hn).trans_eq (add_halves _))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Last
end
