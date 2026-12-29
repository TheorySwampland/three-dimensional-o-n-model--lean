module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.SampleShell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Screen.Pair.Grid
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Separated
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The two reports use the same mesoscopic unit for every placement of
the two separated windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle

open Filter Finset StatisticalMechanics Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open NonGaussian (betaChi boxSum)
open Window
open Ramp (Panel truth)
open Plane (place)
open Recovery.Block
open Recovery.Block.Screen (region)
open Recovery.Relay.Screen (pair_of_covers)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)

theorem sampled_reports {ν : Ramp.Channel.State} (hν : IsFreeBoundaryState betaChi ν)
    {F G : Set ℂ} (hF : Sweep.Window F) (hG : Sweep.Window G)
    (hsep : Disjoint (closure F) (closure G)) {ε : ℝ} (hε : 0 < ε) :
    ∃ J₀ : ℕ, 1024 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J →
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ N : ℝ in atTop, ∀ ω : Circle × ℂ, ω.2 ∈ cell →
      ∀ e : QFTModel.ONModel3D.Site × QFTModel.ONModel3D.Site,
      let r := ⌊N/(J:ℝ)⌋₊
      let A := (sites ω (magnify N F)).image place
      let B := (sites ω (magnify N G)).image place
      let V := region A (800*r)
      let Z := rect e \ (A ∪ B)
      let E := (Ramp.White.table hν (boxSum ν r)).H
      ∃ Y W : Panel, Y.Fits V H ∧ W.Fits V H ∧ Disjoint Y.support W.support ∧
        cmi E (truth B) (truth Z ∪ Y.read) (truth A) ≤ ε ∧
        cmi E (truth Y.support) (truth Z ∪ W.read) (truth A) ≤ ε := by
  obtain ⟨δ,hδ,hgap⟩ := lattice_gap hF isClosed_closure hsep
  obtain ⟨P,hP⟩ := exists_nat_ge (3200/δ)
  refine ⟨max 1024 P,le_max_left _ _,fun J hJ => ?_⟩
  have hJ₁ : 1024 ≤ J := (le_max_left _ _).trans hJ
  have hJ₂ : (P:ℝ) ≤ J := by exact_mod_cast (le_max_right 1024 P).trans hJ
  obtain ⟨R,hR⟩ := sample_shell_extent hF
  obtain ⟨M,hM⟩ := exists_nat_ge (max R 0 + 2)
  obtain ⟨H,hH,he⟩ := pair_of_covers hν (Cover.count M (2*J)) hε
  have hJ' : (0:ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hdiv : Tendsto (fun N : ℝ => N/(J:ℝ)) atTop atTop := by
    simpa only [div_eq_inv_mul,id_eq] using (tendsto_id.const_mul_atTop (inv_pos.mpr hJ'))
  have hf : Tendsto (fun N : ℝ => ⌊N/(J:ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp hdiv
  refine ⟨H,hH,?_⟩
  filter_upwards [hf.eventually he,hf.eventually_ge_atTop 1,eventually_ge_atTop (J:ℝ)]
    with N hscreen hr hN
  intro ω hω e r A B V Z E
  let n := (2*J)*r
  let k := 100*r
  let K := 400*r
  have hn : 0 < N := hJ'.trans_le hN
  have hfloor := Nat.floor_le (div_nonneg hn.le hJ'.le)
  have hceil := Nat.lt_floor_add_one (N/(J:ℝ))
  have hr₀ : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hNn : N ≤ n := by
    have h := (div_lt_iff₀ hJ').mp hceil
    have h' := mul_le_mul_of_nonneg_right hr₀ hJ'.le
    change N ≤ (((2*J)*r : ℕ):ℝ)
    push_cast
    linarith only [h,h']
  have hNK : 2*(((2*K : ℕ)):ℝ) < N*δ := by
    have h := (le_div_iff₀ hJ').mp hfloor
    have hj : 3200 ≤ δ*(J:ℝ) :=
      ((div_le_iff₀' hδ).mp hP).trans (mul_le_mul_of_nonneg_left hJ₂ hδ.le)
    have h₁ := mul_le_mul_of_nonneg_left hj (show 0 ≤ (r:ℝ) from Nat.cast_nonneg _)
    have h₂ := mul_le_mul_of_nonneg_left h hδ.le
    change 2*((2*(400*r) : ℕ):ℝ) < N*δ
    push_cast
    linarith only [h₁,h₂,hr₀]
  have hsize : N*R+2 ≤ (M*n:ℕ) := by
    push_cast
    have h₁ := mul_le_mul_of_nonneg_left (le_max_left R 0) hn.le
    have h₂ := mul_le_mul_of_nonneg_left hM hn.le
    have h₃ := mul_le_mul_of_nonneg_right hNn (show 0 ≤ (M:ℝ) from Nat.cast_nonneg _)
    have h₄ : (1:ℝ) ≤ N := by
      have hj : (1024:ℝ) ≤ J := by exact_mod_cast hJ₁
      linarith only [hj,hN]
    linarith only [h₁,h₂,h₃,h₄]
  have hK : K ≤ n := by
    exact Nat.mul_le_mul_right r (show 400 ≤ 2*J by omega)
  obtain ⟨T,U,hT,hU,hTs,hUs,hTv,hUv,hTr,hUr⟩ := screen_shells (k := k) (K := K)
    (L := 2*J) e (hR ω hω N hn (M*n) hsize) hr le_rfl (by unfold k K; omega)
    hK le_rfl (show Disjoint (region A (2*K)) B from sample_shell_separated hF hG (fun a ha b hb => hgap a ha b (subset_closure hb)) hn hNK)
  have hKV : 2*K = 800*r := by unfold K; omega
  rw [hKV] at hTv hUv
  exact hscreen hT hU hTs hUs hTr hUr hTv hUv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle
end
