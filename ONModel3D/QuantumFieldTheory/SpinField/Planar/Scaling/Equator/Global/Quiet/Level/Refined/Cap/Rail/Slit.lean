module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Rail.Partition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Atom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The far partner can be the whole exterior algebra. Only
its inclusion in the complement of the local disk is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Rail

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Refined.Blend (Growth)
open Refined.Cell (tile algebra pack)
open Refined.Transverse (Circles pack_single)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {Ω x : H} {P Q R X L : VonNeumannAlgebra H} {W : Set ℂ → VonNeumannAlgebra H}
    {ι : Type} [DecidableEq ι] [Fintype ι] {M : Finset ι → VonNeumannAlgebra H}
    {A N S : Set ℂ} {D : ι → Set ℂ} {p c : ℂ} {r b d : ℝ}

open Level.Read

local notation "M₀" => planeNet G.net

theorem slit (m : Seamless M₀) (hc : Corner.Circles G) (hr : Read.Dyadic.Regional G)
    (hN : IsOpen N) (hS : IsOpen S) (hs : S ⊆ closedBall c (d/4)) (hd : 0 < d)
    (he : Disjoint N S) (ha : Nonempty (Transverse.Crossing N c d))
    (hb : 0 < r) (hi : ball c (2*d) ⊆ ball p r) (hx : X ≤ (M₀ (ball c d)).commutant) :
    ∃ C : ℝ, 0 ≤ C ∧ Growth (M₀ (ball p r)) G.vacuum (M₀ N) X (M₀ S) C 30 := by
  obtain ⟨f⟩ := ha
  obtain ⟨b,⟨g⟩⟩ := Read.Cut.chart hN f
  let β := min (1 / (1000*(1+g.cross.C))) (g.cross.margin/(1000*d))
  have hp := g.cross.pos
  have hm := g.cross.thin.1
  have hβ : 0 < β := by unfold β; positivity
  have h₁ : 1000*β*(1+g.cross.C) ≤ 1 := by
    have hh := (le_div_iff₀ (by positivity : (0:ℝ)<1000*(1+g.cross.C))).mp
      (show β ≤ _ from min_le_left _ _)
    linarith only [hh]
  have h₂ : 1000*β*d ≤ g.cross.margin := by
    have hh := (le_div_iff₀ (by positivity : (0:ℝ)<1000*d)).mp
      (show β ≤ _ from min_le_right _ _)
    linarith only [hh]
  obtain ⟨C,hC,hb'⟩ := hr β hβ f.points.card
  have hc' := zero_lt_one.trans_le hC
  refine ⟨2*C*(1+|Real.log b|)^30,by positivity,fun u hu Y hY hn hy => ?_⟩
  let : Nontrivial H := ⟨Y G.vacuum,0,fun h => by simp [h] at hy⟩
  have h := hb' N c d b g h₁ h₂ S _ hS hs he isOpen_ball (Price.dual_disk m hc p hb) hi
  have h₃ := Strong.Opening.separate_frame m hN isOpen_ball (Refined.Cell.disk m c g.size)
  have hQ := join_le.mpr ⟨h₃,hx.trans (le_join_right _ _)⟩
  refine (chargeAt_le_of_interval hy (m.planar.isotone (show N ∩ ball c d ⊆ N from inter_subset_left)) hQ
    (m.planar.locality he) h.apart).trans (chargeAt_le fun F hf hF => ENNReal.ofReal_le_ofReal ?_)
  have hu' := zero_lt_one.trans_le hu
  have h₄ : u ≤ 4*(2*u)^16 := by
    have hh : (2*u)^1 ≤ (2*u)^16 :=
      pow_le_pow_right₀ (by linarith only [hu]) (by decide)
    rw [pow_one] at hh
    linarith only [hu,hh]
  have ht := h.bound Y hY u hu (hn.trans (Real.exp_le_exp.mpr h₄)) F hf hF
  rw [hy,one_pow,mul_one] at ht
  rw [← Read.Mix.gain_unit hy]
  refine (le_mul_of_one_le_left (Read.Mix.gain_nonneg hf h.nested (h.separate hF) _) (one_le_pow₀ (n := 6) hu)).trans
    (ht.trans ?_)
  have hl : 1 ≤ 1+|Real.log b| := le_add_of_nonneg_right (abs_nonneg _)
  calc
    _ ≤ C*(1+|Real.log b|)^30 * (u^30+u^30) := mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide)) hc'.le)
      (add_le_add le_rfl (one_le_pow₀ hu)) (by positivity) (by positivity)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Rail
end
