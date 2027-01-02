module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Gain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Window.Length
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Report

/-! Fix the terminal error and all graph costs before taking the eventual arm and depth windows. The sensor precision may still be increased. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle

open Filter Asymptotics Meet Network
open Real (exp log)
open scoped Topology

variable {κ : Type} {F : Flow.Frame κ} {j b J C d D M k q : ℕ} {v : ℤ}
    {w : ℕ → ℝ} {l : Filter ℕ} {G L δ σ χ W ρ A : ℝ}



variable [Fintype κ]

structure Priced (F : Flow.Frame κ) (ρ χ G L W σ E : ℝ) (j J k m : ℕ) : Prop where
  unit : 1 ≤ j
  room : 0 ≤ W
  extent : 0 ≤ G
  positive : 0 < σ
  original : σ*j ≤ W
  dilated : σ*J ≤ W
  small : (G+3)*W ≤ J
  growth : 3+χ ≤ exp W
  column : Era.charge κ k ρ ≤ exp W
  length : (m:ℝ) ≤ Lag.Band.span F * j
  offset : 4*L*W ≤ j
  paid : 2*exp (-1*j) + exp (overhead F G L * W)*ρ^m ≤ E

theorem prices (F : Flow.Frame κ) (hw : PositiveScale l w)
    (hC : 1 ≤ C) (hρ : 0 < ρ) (hr : ρ < 1) (hG : 0 ≤ G) (L χ : ℝ) (k M : ℕ) :
    ∀ᶠ b in atTop, ∀ᶠ D in atTop, ∃ σ ∈ Set.Ioo (0:ℝ) 1, ∀ᶠ s in l,
      Priced F ρ χ G L (Meet.window w s) σ (w s^M) (depth w D s) (C*depth w D s) k
        (2*depth w b s) := by
  have ht := Real.tendsto_exp_atTop.comp hw.window_top
  filter_upwards [gain hw hρ hr (overhead F G L) M] with b hb
  filter_upwards [hb,Window.reserve hw F b,late_price hw G,eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (4*L)] with D hu hh hl hd hp
  obtain ⟨σ,hσ,hj⟩ := rate hw D C
  refine ⟨σ,hσ,?_⟩
  filter_upwards [hu,hh,hl,hj,hw.large,ht.eventually_ge_atTop (3+χ),
    ht.eventually_ge_atTop (Era.charge κ k ρ),(Whitney.Read.depth_top hw hd).eventually_ge_atTop 1]
      with s hs he hf hδ h₀ h₁ h₂ hn
  have hv := zero_le_one.trans h₀
  exact ⟨hn,hv,hG,hσ.1,hδ.1,hδ.2,hf.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ hC)),
    h₁,h₂,he,(mul_le_mul_of_nonneg_right hp hv).trans (lower_depth w D s),hs⟩

theorem Priced.delayed {E : ℝ} {m : ℕ} (h : Priced F ρ χ G L W σ E j J k m)
    (hv : (v.natAbs:ℝ) ≤ L*W) : 4*v.natAbs ≤ j := by
  exact_mod_cast (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 4)).trans
    ((mul_assoc 4 L W).symm.trans_le h.offset)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
