module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior.Reduce
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior.Interval
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior.Conditional.Cost
import Mathlib.Tactic.Ring

/-! On an actual interval the clipped dual test of the difference of
the two starting laws equals a sum of internal conditional log feedbacks
up to a superlinear error. The horizon precedes all spatial weights. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior

open MeasureTheory NonGaussian Reference
open Meet.Reading (record)
open Meet.Clipping (direct)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

private theorem collect {X Y Z W a b c : ℝ} (hX : |X - (Y + Z)| ≤ a)
    (hY : |Y| ≤ b) (hZ : |Z-W| ≤ c) : |X-W| ≤ a+b+c := by
  have h := (abs_add_le (X-(Y+Z)) Y).trans (add_le_add hX hY)
  rw [show X-(Y+Z)+Y = X-Z by ring] at h
  exact (abs_sub_le X Z W).trans (add_le_add h hZ)

theorem expansion {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∃ L₀ : ℕ, ∀ N₀ : ℕ, ∃ C₀ > (0:ℝ), ∀ (κ : ℝ) (r : ℕ),
      ∃ H₀ ≥ (1:ℝ), ∀ H ≥ H₀, ∃ δ > (0:ℝ), δ ≤ 1 ∧ ∀ J a : ℕ,
      ∃ C > (0:ℝ), ∃ b : ℕ, ∀ d : ℝ, 0 < d → d ≤ δ →
      ∃ t : ℕ, 0 < t ∧ (t:ℝ) ≤ C₀ * (1-Real.log d) ∧
      ∀ N : ℕ, ∃ s : ℕ, ∃ h : N ≤ s, N+16 ≤ s ∧
        H * (1 + (N:ℝ) + (1 - Real.log d)) ≤ s ∧
        (s:ℝ) ≤ C₀ * (H+3) * (1 + (N:ℝ) + (1 - Real.log d)) ∧
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
        {K : Channel (width r) A} {ε : ℝ} {p q : ℕ → Letters A} {k : ℕ} {u : ℝ}
        (hc : Meet.Mixing.Interior K) (hκ : 0 < κ)
        (I : Interval ν hc κ ε L₀ t (2*J) a d p q) (f : Word A N → ℝ),
        (0:Site) ∉ K.cell → 0 < r → ε ≤ η → N₀+2 ≤ 2*J → k ≤ J →
        (k:ℝ).HolderConjugate u →
        mixtureMoment (record (p 0) (q 0) (box N)) u f ≤ 1 →
        (∀ x, |f x| ≤ d^(-(N₀:ℝ))) →
        |direct (record (p 0) (q 0) (box N)) f - core hc hκ I.right h t p f| ≤
          C * (1+(N:ℝ))^b * d^(7/4:ℝ) := by
  obtain ⟨η,hη,L₀,h⟩ := reduce hν
  refine ⟨η,hη,L₀,fun N₀ => ?_⟩
  obtain ⟨C₀,hC₀,h₀⟩ := h N₀
  refine ⟨C₀,hC₀,fun κ r => ?_⟩
  obtain ⟨H₀,hH₀,h₁⟩ := h₀ κ r
  refine ⟨H₀,hH₀,fun H hH => ?_⟩
  obtain ⟨δ,hδ,hδ',h₂⟩ := h₁ H hH
  refine ⟨δ,hδ,hδ',fun J a => ?_⟩
  obtain ⟨C,hC,b,hfee⟩ := expense κ J a r hC₀ (hH₀.trans hH)
  refine ⟨C,hC,b,fun d hd hd' => ?_⟩
  obtain ⟨t,ht,ht',h₃⟩ := h₂ d hd hd'
  refine ⟨t,ht,ht',fun N => ?_⟩
  obtain ⟨s,hNs,hs,hlo,hhi,hr⟩ := h₃ N
  refine ⟨s,hNs,hs,hlo,hhi,?_⟩
  intro A _ _ _ _ K ε p q k u hc hκ I f ho hr' hε hN hJ hu hf hb
  obtain ⟨hend,hcore⟩ := hr hc hκ I.right f ho hr' hε I.initial I.visits
    (fun i hi => (I.step i hi).2) I.left (J := J) (by omega) (I.small t le_rfl) hb
  have hv := Variation.read_bound hc hκ I.left I.right hNs I.step hu hJ hd
    (fun i hi => I.small i hi.le) hf hb
  rw [Temporal.read_eq] at hv
  exact (collect hv hend hcore).trans
    (hfee N₀ N s hN (by exact_mod_cast (show 1 ≤ t from ht)) hd (hd'.trans hδ') hhi ht')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior
