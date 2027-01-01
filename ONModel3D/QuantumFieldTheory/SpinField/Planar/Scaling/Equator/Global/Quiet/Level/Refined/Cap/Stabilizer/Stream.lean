module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Fast.Fit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Passage.Head
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Scene
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single vector prepared on every disk has finite information across every positive gap and on each transverse slit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer

open Set Metric Filter
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open Refined.Congruence (Scene)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x y Ω : H} {z : ℂ} {u s r b : ℝ}

local notation "M" => planeNet G.net
local notation "W" => placed (planeNet G.net) s

def OnDisk (G : Ground H) (x : H) : Prop :=
  ∀ p : ℂ, ∀ r > (0:ℝ), ∃ C : ℝ,
    Passage.Stream (planeNet G.net (ball p r)) G.vacuum (fun _ => x) x C

theorem vacuum (hΩ : ‖G.vacuum‖ = 1) : OnDisk G G.vacuum := by
  intro p r _
  have h : Prepares (M (ball p r)) G.vacuum G.vacuum 0 := by
    intro k hk
    refine ⟨1,one_mem _,(show ‖(1 : H →L[ℂ] H)‖ ≤ 1 from ContinuousLinearMap.norm_id_le).trans (Real.one_le_exp (Nat.cast_nonneg _)),?_⟩
    simp
  exact ⟨0,hΩ,fun _ => hΩ,le_rfl,tendsto_const_nhds,h,fun _ => h⟩

theorem all_disk (m : Seamless M) (h : ∀ l > (0:ℝ), ∃ A,
    Fast.Ready (placed (planeNet G.net) l (ball 0 6)) G.vacuum x A) : OnDisk G x := by
  intro p r hr
  let l := ‖p‖+r
  have hl : 0 < l := add_pos_of_nonneg_of_pos (norm_nonneg _) hr
  obtain ⟨A,ha⟩ := h l hl
  rw [Scalar.position hl,smul_zero] at ha
  have hh : ball p r ⊆ ball (0:ℂ) (l*6) := by
    intro z hz
    rw [mem_ball] at hz ⊢
    have ht := dist_triangle z p (0:ℂ)
    rw [dist_zero_right p] at ht
    unfold l
    linarith only [hz,ht,hr,norm_nonneg p]
  have he := ha.prepares.mono (m.planar.isotone hh) le_rfl
  exact ⟨_,ha.unit,fun _ => ha.unit,mul_nonneg (by norm_num) (zero_le_one.trans ha.one),
    tendsto_const_nhds,he,fun _ => he⟩

theorem OnDisk.placed (g : OnDisk G x) (hs : 0 < s) (p : ℂ) (hr : 0 < r) :
    ∃ C, Passage.Stream (W (ball p r)) G.vacuum (fun _ => x) x C := by
  rw [Scalar.position hs]
  exact g _ _ (mul_pos hs hr)

variable [TopologicalSpace.SeparableSpace H]

theorem OnDisk.state (g : OnDisk G x) (h : Surface.State G y s) (hR : Read.Dyadic.Regional G) :
    Surface.State G x s := by
  refine ⟨h.net,h.circles,h.scale,?_,h.vacuum⟩
  intro d hd N S T c he
  obtain ⟨_,hv⟩ := g c _ (mul_pos two_pos hd)
  exact (Passage.geometry h.net h.circles hR he hd hv).finite

theorem OnDisk.pair (g : OnDisk G x) (h : Surface.State G y s) (hR : Read.Dyadic.Regional G)
    (p : ℂ) (hb : 0 < b) (hr : b < r) :
    FiniteInfo x (W (ball p b)) (W (ball p r)).commutant := by
  obtain ⟨_,hv⟩ := g.placed h.scale p (hb.trans hr)
  exact (Passage.placed_disk h.net h.circles hR h.scale p hb hr hv).finite

theorem OnDisk.outside (g : OnDisk G x) (h : Surface.State G y s) (hR : Read.Dyadic.Regional G)
    (hx : ‖x‖ = 1) (hb : 0 < b) {A : Set ℂ} (ho : IsOpen A) (ha : closure (ball z b) ⊆ A) :
    FiniteInfo x (W A).commutant (W (ball z b)) := by
  have hc : IsCompact (closure (ball z b)) := isBounded_ball.isCompact_closure
  obtain ⟨δ,hδ,ht⟩ := hc.exists_thickening_subset_open ho ha
  have hi : ball z (δ+b) ⊆ A := by
    rw [← _root_.thickening_ball hδ hb]
    rwa [thickening_closure] at ht
  have m := (h.net.placed h.scale).planar
  have hd := g.pair h hR z hb (lt_add_of_pos_left b hδ)
  have he := hd.swap hx (show Apart (W (ball z b)) (W (ball z (δ+b))).commutant by
    rw [Apart,VonNeumannAlgebra.commutant_commutant]
    exact m.isotone (ball_subset_ball (le_add_of_nonneg_left hδ.le)))
  exact he.mono hx (anti (m.isotone hi)) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer
end
