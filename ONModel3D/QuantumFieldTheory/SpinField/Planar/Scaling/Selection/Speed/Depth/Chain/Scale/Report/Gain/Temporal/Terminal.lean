module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Start
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Endpoint.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Signed
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Start
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Decay
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Cost
import Mathlib.Tactic.Positivity

/-! Eliminate the terminal term of the finite reverse expansion.
The horizon is chosen before the test radius and the spatial weight.
It works simultaneously at every realized starting site. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal

open Filter MeasureTheory Reference NonGaussian
open Meet.Reading
open Meet.Clipping (direct)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

theorem terminal {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∃ L₀ : ℕ, ∀ N₀ : ℕ, ∃ C₀ > (0:ℝ), ∀ d : ℝ, 0 < d → d ≤ 1 →
      ∃ t : ℕ, 0 < t ∧ (t:ℝ) ≤ C₀ * (1-Real.log d) ∧
      ∀ N : ℕ, ∃ s : ℕ, ∃ h : N ≤ s, N+16 ≤ s ∧
        (s:ℝ) ≤ C₀ * (1 + (N:ℝ) + (1 - Real.log d)) ∧
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
        {r J a : ℕ} {K : Channel (width r) A} {κ ε : ℝ} {q : ℕ → Letters A} {p : Letters A}
        (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ)
        (f : Word A N → ℝ), (0:Site) ∉ K.cell → 0 < r → ε ≤ η →
        Realized ν hc (q 0) ε L₀ t → (∀ j < t, K.push (q j) = q (j+1)) →
        Lower p κ → 0 < J → distance (2*J) a p (q t) ≤ d →
        (∀ x, |f x| ≤ d^(-(N₀:ℝ))) →
        |direct (record p (q t) (box s)) (Spatial.clipped hc hκ hq h f t)| ≤
          4 * ((1+(N:ℝ))^2*d^2) + Variation.cost κ J a N₀ s d := by
  obtain ⟨C,hC,hdec⟩ := decay hν
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.mp hdec
  obtain ⟨η,C',c,hη,hC',hc,hsp⟩ := Spatial.approximation hν
  refine ⟨η,hη,L₀,fun N₀ => ?_⟩
  obtain ⟨C₀,hC₀,hcost⟩ := cost hC hC' hc N₀ 2
  refine ⟨C₀,hC₀,fun d hd hd' => ?_⟩
  obtain ⟨k,hk,hall⟩ := hcost d hd hd'
  refine ⟨k+1,Nat.succ_pos _,hk,fun N => ?_⟩
  obtain ⟨s,hs,hsize,hfee⟩ := hall N
  have h : N ≤ s := by omega
  refine ⟨s,h,hs,hsize,?_⟩
  intro A _ _ _ _ r J a K κ ε q p hc hκ hq f ho hr hε hreal hstep hp hJ ha hf
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have : BorelSpace A := ⟨by
    rw [borel_eq_top_of_discrete]
    exact top_le_iff.mp fun _ _ => MeasurableSet.of_discrete⟩
  unfold Realized at hreal
  obtain ⟨⟨L,hL,P,hP⟩,hv⟩ := hreal
  let B := 2 * d^(-(N₀:ℝ))
  have hB : 0 ≤ B := by unfold B; positivity
  let hpos := fun j => positive (hq j) hκ
  let f₀ := fun x => f x - Meet.Mixing.mean (q 0) (box N) f
  obtain ⟨hzero,hb⟩ := center (hpos 0) f hf
  have hu := hL₀ L hL P hP hc ho hr hpos hstep f₀ hB hb hzero
  have hl := hsp hc hκ hq h f₀ hstep hB hb hε (fun i hi _ => hv i hi s (by omega))
  let G := Spatial.tower hpos ((Hilbert.tests (q 0)).expand (box N) f₀) (k+1) hstep
  let Y := (Hilbert.tests (q (k+1))).expand (box s) (Spatial.clipped hc hκ hq h f₀ (k+1))
  have hY : ‖Y‖ ≤ (1 + (N:ℝ))^2 * d^2 := by
    calc
      _ = ‖G - (G - Y)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖G‖ + ‖G - Y‖ := norm_sub_le _ _
      _ ≤ _ := (add_le_add (Real.le_sqrt_of_sq_le hu) hl).trans hfee
  have hsup : ∀ x, |Spatial.clipped hc hκ hq h f₀ (k+1) x| ≤ B :=
    Variation.bound hκ hq (Critical.Cut.box_subset (Tree.le_combine s r))
      (Meet.Terminal.support hc s) (fun x => f₀ (Meet.Reading.project (Critical.Cut.box_subset h) x))
      (fun _ => hb _) (k+1)
  rw [← clipped_direct_sub_const hc hκ hq h f (Meet.Mixing.mean (q 0) (box N) f)]
  exact (signed hκ hd hp (hq (k+1)) hJ ha _ hsup).trans
    (add_le_add (mul_le_mul_of_nonneg_left hY (by norm_num)) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal
