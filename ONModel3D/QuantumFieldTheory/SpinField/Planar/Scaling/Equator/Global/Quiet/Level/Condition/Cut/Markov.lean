module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Turn.Ensemble
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Chain.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Information
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A separating record in a finite system of continuous spins. After
the record has been added the two factors of the weight give independent
integrals. The information with the far side is therefore bounded by
the information with the record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Cut

open MeasureTheory Finset StatisticalMechanics
open Equator.Prior.Volume (Config Weight haar mean blend blend_of_mem blend_of_notMem
  continuous_blend integral_mul inter_eq union_eq)
open Turn (ensemble ensemble_fits)
open UniqueCFT.Entropy (cmi_chain)

variable {C J T P Q : Finset Site} {F : Config → ℝ} {w : Weight}

structure Factors (F : Config → ℝ) (C T : Finset Site) where
  f : Config → ℝ
  g : Config → ℝ
  cf : Continuous f
  cg : Continuous g
  pf : ∀ σ, 0 < f σ
  pg : ∀ σ, 0 < g σ
  left : DependsOn f (↑(C ∪ T) : Set Site)
  right : DependsOn g (C : Set Site)ᶜ
  value : ∀ σ, F σ = f σ * g σ

theorem Factors.mean_eq (h : Factors F C T) (hj : T ⊆ J) (σ : Config) :
    mean J F σ = mean J h.f σ * mean J h.g σ := by
  have cm : Continuous fun τ => blend J σ τ := (continuous_blend J).comp (Continuous.prodMk_right _)
  have hf : DependsOn (fun τ => h.f (blend J σ τ)) (C : Set Site) := by
    intro τ ρ hr
    refine h.left fun x hx => ?_
    by_cases hm : x ∈ J
    · rw [blend_of_mem hm,blend_of_mem hm]
    rw [blend_of_notMem hm,blend_of_notMem hm]
    exact hr x ((mem_union.mp hx).resolve_right fun ht => hm (hj ht))
  have hg : DependsOn (fun τ => h.g (blend J σ τ)) (C : Set Site)ᶜ := by
    intro τ ρ hr
    refine h.right fun x hx => ?_
    by_cases hm : x ∈ J
    · rw [blend_of_mem hm,blend_of_mem hm]
    rw [blend_of_notMem hm,blend_of_notMem hm]
    exact hr x hx
  simp only [mean,h.value]
  exact integral_mul (h.cf.comp cm) (h.cg.comp cm) C hf hg

private theorem drop_mean {D : Set Site} (h : DependsOn F D)
    (hs : ∀ x ∈ D, x ∈ P → x ∈ J) : mean (J ∪ P) F = mean J F := by
  funext σ
  refine integral_congr_ae (.of_forall fun τ => h fun x hx => ?_)
  by_cases hj : x ∈ J
  · rw [blend_of_mem (mem_union_left _ hj),blend_of_mem hj]
  rw [blend_of_notMem (show x ∉ J ∪ P from fun h =>
    hj ((mem_union.mp h).elim id (hs x hx))),blend_of_notMem hj]

theorem info_eq (w : Weight) (J : Finset Site) (hd : Disjoint P Q) :
    Equator.Prior.cmi (ensemble w) J P Q = w.expect (w.info (J ∪ P) (J ∪ Q)) := by
  have he (S : Finset Site) := (ensemble_fits w S).entropy
  have hl := w.continuous_log
  simp only [Equator.Prior.cmi,he]
  unfold Weight.info
  rw [inter_eq hd,union_eq]
  erw [w.expect_sub (((hl _).add (hl _)).sub (hl _)) (hl _),
    w.expect_sub ((hl _).add (hl _)) (hl _),w.expect_add (hl _) (hl _)]
  ring

theorem info_nonneg (w : Weight) (J : Finset Site) (hd : Disjoint P Q) :
    0 ≤ Equator.Prior.cmi (ensemble w) J P Q :=
  (info_eq w J hd).symm ▸ w.expect_info_nonneg _ _

theorem markov (h : Factors w.f C T) (hj : T ⊆ J) (hp : P ⊆ C) (hq : Disjoint Q C) :
    Equator.Prior.cmi (ensemble w) J P Q = 0 := by
  have hd := hq.symm.mono_left hp
  have hf (Z : Finset Site) (hz : T ⊆ Z) : mean (Z ∪ Q) h.f = mean Z h.f :=
    drop_mean h.left fun _ hx hy =>
      hz ((mem_union.mp hx).resolve_left fun hc => disjoint_left.mp hq hy hc)
  have hg (Z : Finset Site) : mean (Z ∪ P) h.g = mean Z h.g :=
    drop_mean h.right fun _ hx hy => (hx (hp hy)).elim
  have hk (Z : Finset Site) (hz : T ⊆ Z) (σ : Config) :
      w.dens Z σ = mean Z h.f σ * mean Z h.g σ := h.mean_eq hz σ
  have hz : w.info (J ∪ P) (J ∪ Q) = fun _ => 0 := by
    funext σ
    have hr : w.dens (J ∪ P ∪ Q) σ * w.dens J σ = w.dens (J ∪ P) σ * w.dens (J ∪ Q) σ := by
      rw [hk _ (hj.trans (subset_union_left.trans subset_union_left)),
        hk _ hj,hk (J ∪ P) (hj.trans subset_union_left),hk (J ∪ Q) (hj.trans subset_union_left),
        hf _ (hj.trans subset_union_left),hf J hj,union_right_comm J P Q,hg,hg]
      ring
    rw [Weight.info,inter_eq hd,union_eq,← Real.log_mul (w.dens_pos _ _).ne'
      (w.dens_pos _ _).ne',hr,Real.log_mul (w.dens_pos _ _).ne' (w.dens_pos _ _).ne']
    ring
  rw [info_eq w J hd,hz,w.expect_const]

theorem through (h : Factors w.f C T) (hp : P ⊆ C) (hq : Disjoint Q C)
    (ht : Disjoint P T) (J : Finset Site) :
    Equator.Prior.cmi (ensemble w) J P Q ≤ Equator.Prior.cmi (ensemble w) J P T := by
  have hn := info_nonneg w (J ∪ Q) ht
  have hz := markov h (subset_union_right : T ⊆ J ∪ T) hp hq
  rw [Chain.prior] at hn hz
  rw [Chain.prior,Chain.prior]
  have he := cmi_chain (Equator.Prior.entropy (ensemble w)) P J T Q
  rw [hz,add_zero,union_comm T Q,cmi_chain] at he
  exact (le_add_of_nonneg_right hn).trans_eq he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Cut
end
