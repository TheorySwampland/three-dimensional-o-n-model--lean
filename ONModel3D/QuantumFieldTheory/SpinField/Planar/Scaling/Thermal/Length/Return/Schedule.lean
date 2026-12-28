module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Block

/-! A bad set of thermal intervals generates one sequence of actual
fields. The field index is two steps above the outer radius of the
reflecting window. All fixed gaps are tested on the same sequence. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Filter NonGaussian
open Collision.Fusion (Slope)
open scoped Topology

structure Schedule (D : ℝ) where
  b : ℕ → Band
  u : ℕ → ℕ
  grows : Tendsto u atTop atTop
  window : ∀ k, (2 : ℝ)^(u k) * m (b k) ≤ D
  vanishing : Tendsto (fun k => (2 : ℝ)^(u k) * m (b k)) atTop (𝓝 0)
  moves : ∀ d : ℕ, ∀ᶠ k : ℕ in atTop, k ∈ middle →
    b (k+d) = b k ∧ u (k+d) = u k + d ∧ b (k-d) = b k ∧ u (k-d) + d = u k

variable {D c M : ℝ}

theorem schedule (hD : 0 < D) (hc : 0 < c) (hd : Density D c)
    (h : Meeting D) (hcomp : Comparison D M) (hg : WindowGap D) (hbad : ¬ NoPlateau) :
    ∃ (s : Schedule D) (ρ : Slope) (C : ℝ), 3/2 ≤ ρ.val ∧ 1 ≤ C ∧
      ∀ d : ℕ, 10 ≤ d → ∀ᶠ k in atTop,
        Pair D ρ C (s.b k) (s.u k - 2 - d) (s.u k - 2) := by
  unfold NoPlateau at hbad
  push Not at hbad
  obtain ⟨K,_,b,i,j,hb,_,_,hlen,hlim,hflat⟩ := hbad
  obtain ⟨ρ,hρ,hall⟩ := records hc hd h hcomp hg
  obtain ⟨C,hC,hrec⟩ := hall K
  have choose_row (s : ℕ) : ∃ n ≥ s, 8^(s+1)+2 ≤ j n - i n ∧
      (2:ℝ)^(j n) * m (b n) ≤ D :=
    ((eventually_ge_atTop s).and ((hlen.eventually_ge_atTop _).and
      (hlim.eventually_le_const hD))).exists
  choose a ha hl hw using choose_row
  let n (k : ℕ) := a (Nat.log 8 k)
  let t (k : ℕ) : Band := ⟨b (n k),hb _⟩
  let u (k : ℕ) := i (n k) + k + 2
  have hn : Tendsto n atTop atTop := (tendsto_atTop_mono ha tendsto_id).comp block_grows
  have hu : Tendsto u atTop atTop :=
    tendsto_atTop_mono (show ∀ k : ℕ, k ≤ u k by intro k; unfold u; omega) tendsto_id
  have huj (k : ℕ) : u k ≤ j (n k) := by
    have hs := hl (Nat.log 8 k)
    have hk := Nat.lt_pow_succ_log_self (by decide : 1 < 8) k
    unfold u n
    omega
  have hm (k : ℕ) : (2:ℝ)^(u k) * m (t k) ≤ (2:ℝ)^(j (n k)) * m (b (n k)) :=
    dyadic_mono (in_band (hb _)) (huj k) le_rfl
  have hw' (k : ℕ) : (2:ℝ)^(u k) * m (t k) ≤ D := (hm k).trans (hw _)
  have hz : Tendsto (fun k => (2:ℝ)^(u k) * m (t k)) atTop (𝓝 0) :=
    squeeze_zero (fun k => mul_nonneg (by positivity) (m_nonneg (in_band (t k).property))) hm
      (hlim.comp hn)
  refine ⟨⟨t,u,hu,hw',hz,?_⟩,ρ,C,hρ,hC,?_⟩
  · intro d
    filter_upwards [middle_shift d, eventually_ge_atTop d] with k hk hkd he
    have h₁ : n (k+d) = n k := congrArg a (hk he).1
    have h₂ : n (k-d) = n k := congrArg a (hk he).2
    refine ⟨Subtype.ext (congrArg b h₁),?_,Subtype.ext (congrArg b h₂),?_⟩ <;>
      simp only [u, h₁, h₂] <;> omega
  · intro d hd'
    filter_upwards [eventually_ge_atTop d] with k hk
    have h₁ : i (n k) ≤ u k - 2 - d := by unfold u; omega
    have h₂ : u k - 2 - d + 10 ≤ u k - 2 := by unfold u; omega
    exact hrec (t k) _ _ h₂
      (dyadic_mono (in_band (t k).property) (Nat.sub_le _ _) (hw' k))
      (hflat (n k) _ _ h₁ h₂ ((Nat.sub_le _ _).trans (huj k)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
