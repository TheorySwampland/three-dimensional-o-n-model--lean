module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Velocity

/-! Assemble the two signed tests from one partition. All shell
constants are chosen before taking the mesh limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common

open Critical NonGaussian Filter Cover
open Speed (spacing error)
open Contact (width)
open Ward.Blur (ShellBound)

variable {ν : Law} {U : ℝ → Raw} {A D η h ξ σ C κ ρ : ℝ} {J : ℕ}

def Network (ν : Law) (U : ℝ → Raw) (ξ σ : ℝ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ t in atTop,
    Prepared ν (U t) t (error ξ t ^ σ) (width ξ (2*σ) t) B

theorem Uniform.shell (hu : Uniform ν J A D η) (hν : IsFreeBoundaryState betaChi ν)
    (hj : 4096 ≤ J) (hA : 0 < A) (hD : 0 < D) (hη : 0 < η) (hρ : ρ < η/2)
    {p : RealTest} {i : Separate.Test} {t₀ : ℝ} (hn : 0 < i.n)
    (hh : 0 < h) (hu' : h ≤ 1) (hi : FixedRadius ν i h)
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hσ : 0 < σ) (hU : Network ν U ξ σ) :
    ShellBound ν U p i hn h t₀ ρ ξ σ := by
  obtain ⟨F,hF,hmag⟩ := magnetic hν
  obtain ⟨B,hB,hnet⟩ := hU
  have ht := total_pos hj i.n hF hD hh
  have hf := fee_pos hB η
  refine ⟨2,η/2,1 + |Real.log (1/1000)|,A * fee B η * total J i.n F D h,σ*η,
    hρ,by positivity,by positivity,?_⟩
  filter_upwards [hnet,hi.layout p hξ hξ₁ hσ hh hu',eventually_pairs ν p hξ hξ₁ hσ,
    eventually_shifted hξ hξ₁ hσ t₀,Ward.Blur.eventually_room hξ hξ₁ hσ,
    (Contact.tendsto_width hξ hξ₁ (by positivity : 0 < 2*σ)).eventually_ge_atTop (16*J)]
      with t hw hl hp hs hr hm
  obtain ⟨b,hb⟩ := hu.charge hν hj hA hD hη hl.1 hm hB hw
  rw [Real.rpow_mul (Speed.error_pos ξ t).le]
  intro hM
  refine ⟨b,i.l,fun _ => 0,?_,?_⟩
  · refine hb.control (by positivity) hl.1.positive hn hM (fun k hk => (hs k hk).1) ?_
    exact fun x hx => hmag.word_fits hν hF hD hj hm hl.1 hr.1 i.l (hl.2.1 x hx)
      (hi _ x hx).2
  refine hb.control (by positivity) hl.1.positive (by decide : 0 < 2) hM (fun k hk => (hs k hk).1) ?_
  exact fun x hx => hmag.pair_fits hν hF hj hm hl.1 hr.1 i.n (fun _ => 0)
    (hl.2.2 x hx) (hp x hx).1

theorem ready (hν : IsFreeBoundaryState betaChi ν)
    (hC : 0 < C) (hκ : 0 < κ) (hsingle : Single.Bound ν C κ) :
    ∃ η > (0 : ℝ), ∀ {ρ : ℝ}, ρ < η → ∀ {U : ℝ → Raw} {p : RealTest}
      {i : Separate.Test} {h ξ σ t₀ : ℝ} (hn : 0 < i.n),
      0 < h → h ≤ 1 → FixedRadius ν i h → 0 < ξ → ξ < 1 → 0 < σ →
      Network ν U ξ σ → ShellBound ν U p i hn h t₀ ρ ξ σ := by
  obtain ⟨J,A,D,η,hj,hA,hD,hη,hu⟩ := uniform hν hC hκ hsingle
  refine ⟨η/2,by positivity,?_⟩
  intro ρ hρ U p i h ξ σ t₀ hn
  exact hu.shell hν hj hA hD hη hρ hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common
end
