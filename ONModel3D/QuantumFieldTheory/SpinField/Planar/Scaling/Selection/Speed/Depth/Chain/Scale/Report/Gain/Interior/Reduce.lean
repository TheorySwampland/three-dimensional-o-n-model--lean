module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior.Conditional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Horizon
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Start
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! On every actual interval a full finite ratio may be replaced by the
ratio conditioned on the common outer shell. At the same time horizon,
the remaining terminal test is within its one-step allowance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior

open MeasureTheory NonGaussian Reference
open Recovery.Layer.Band
open Recovery.Layer.Band.Tree (word combine)
open Recovery.Letter (Word)
open Meet.Reading (positive project)
open Meet.Taylor (table kernel direction)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical


open Meet.Reading (record)
open Meet.Clipping (direct)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {r N s : ℕ} {K : Channel (width r) A} {p q : ℕ → Letters A} {κ : ℝ}

def core (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)
    (h : N ≤ s) (t : ℕ) (p : ℕ → Letters A) (f : Word A N → ℝ) :=
  total hc hκ hq h t p f (fun i => direction (p i) (q i) (shell r (s/2) s))

theorem reduce {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∃ L₀ : ℕ, ∀ N₀ : ℕ, ∃ C₀ > (0:ℝ), ∀ (κ : ℝ) (r : ℕ),
      ∃ H₀ ≥ (1:ℝ), ∀ H ≥ H₀, ∃ δ > (0:ℝ), δ ≤ 1 ∧ ∀ d : ℝ, 0 < d → d ≤ δ →
      ∃ t : ℕ, 0 < t ∧ (t:ℝ) ≤ C₀ * (1-Real.log d) ∧
      ∀ N : ℕ, ∃ s : ℕ, ∃ h : N ≤ s, N+16 ≤ s ∧
        H * (1 + (N:ℝ) + (1 - Real.log d)) ≤ s ∧
        (s:ℝ) ≤ C₀ * (H+3) * (1 + (N:ℝ) + (1 - Real.log d)) ∧
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
        {J a : ℕ} {K : Channel (width r) A} {ε : ℝ} {p q : ℕ → Letters A}
        (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ)
        (f : Word A N → ℝ), (0:Site) ∉ K.cell → 0 < r → ε ≤ η →
        Temporal.Realized ν hc (q 0) ε L₀ t →
        (∀ i < t, ∀ j ≥ 4, Tree.Visits ν (q i).toMeasure id (Meet.Terminal.rule hc) j ε) →
        (∀ j < t, K.push (q j) = q (j+1)) →
        (∀ j, Lower (p j) κ) → 0 < J → distance (2*J) a (p t) (q t) ≤ d →
        (∀ x, |f x| ≤ d^(-(N₀:ℝ))) →
        |direct (record (p t) (q t) (box s)) (Spatial.clipped hc hκ hq h f t)| ≤
          4 * ((1+(N:ℝ))^2*d^2) + Variation.cost κ J a N₀ s d ∧
        |Temporal.total hc hκ hq h t p f - core hc hκ hq h t p f| ≤ d^2 := by
  obtain ⟨η,hη,L₀,horizon⟩ := Temporal.horizon hν
  obtain ⟨ε,C,c,hε,hC,hc,hsum⟩ := sum_bound hν
  refine ⟨min η ε,lt_min hη hε,L₀,fun N₀ => ?_⟩
  obtain ⟨C₀,hC₀,hchoose⟩ := horizon N₀
  refine ⟨C₀,hC₀,fun κ r => ?_⟩
  obtain ⟨D,hD,hout⟩ := outside_bound κ r
  obtain ⟨H₀,hH₀,hfee⟩ := rate (mul_pos hC hD) hc hC₀ N₀ 3
  refine ⟨H₀,hH₀,fun H hH => ?_⟩
  obtain ⟨δ,hδ,hδ',ht⟩ := hchoose H (hH₀.trans hH)
  refine ⟨δ,hδ,hδ',fun d hd hd' => ?_⟩
  obtain ⟨t,ht₀,ht',hall⟩ := ht d hd hd'
  refine ⟨t,ht₀,ht',fun N => ?_⟩
  obtain ⟨s,h,hs,hlo,hhi,hterm⟩ := hall N
  refine ⟨s,h,hs,hlo,hhi,?_⟩
  intro A _ _ _ _ J a K ε' p q hK hκ hq f ho hr hε' hv hv' hstep hp hJ ha hf
  refine ⟨hterm hK hκ hq f ho hr (hε'.trans (min_le_left _ _)) hv hstep (hp t) hJ ha hf,?_⟩
  have hfloor : 0 ≤ 1+(N:ℝ)+(1-Real.log d) := by
    linarith only [Real.log_nonpos hd.le (hd'.trans hδ'),Nat.cast_nonneg (α := ℝ) N]
  obtain ⟨hN,_,hg,hg',hb⟩ := hfee hd (hd'.trans hδ') N s t (Nat.cast_nonneg _) ht'
    ((mul_le_mul_of_nonneg_right hH hfloor).trans hlo)
  let g := fun i => direction (p i) (q i) (shell r (s/2) s)
  have hG (i : ℕ) (_ : i < t) :
      Meet.Mixing.second (q i) (shell r (s/2) s) (g i) ≤ D * (1+(s:ℝ))^3 :=
    hout hκ (hp i) (hq i) _ _
  exact (hsum hK hκ hq p h f g hN hg hg' (by positivity : 0 ≤ d^(-(N₀:ℝ))) hf
    (hε'.trans (min_le_right _ _)) hD.le hG hstep hv.2 hv').trans hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior
end
