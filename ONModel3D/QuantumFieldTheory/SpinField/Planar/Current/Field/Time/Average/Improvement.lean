module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average.Parameter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Cycle.Closed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak.Control

/-! Reduce both trial moments on every subblock of the intact chart.
The order, stride and separation threshold are fixed before the target
reduction. Only the absolute tolerance depends on the largest scale. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average

open NonGaussian.Threshold (free_at_chi)

variable {ρ : ℝ}

/-- Odd moments expose one excess positive double charge. Exchanging
its field partner allows the required small gain on each subblock. -/
theorem improves (hρ : 0 ≤ ρ) (hr : ρ < 3) (m : ℕ) (ho : Odd m)
    (hm : 3 ≤ m) (n : ℕ) : Weak.Improves ρ m n := by
  obtain ⟨C,hC,hchart⟩ := chart free_at_chi hρ hr m n
  obtain ⟨K,hK,j₁,hturn⟩ := Mark.turn free_at_chi C hC m n
  obtain ⟨H,j₂,hH,hclosed⟩ := Cycle.closed hρ hr m n
  refine ⟨max j₁ j₂,fun a ha => ?_⟩
  obtain ⟨θ,ε,U₀,hθ,hθ',hε,h₀,hgain,hQ,hsmall⟩ := parameter m hC hK H ha
  refine ⟨θ,ε,U₀,hθ,hε,h₀,fun N => ?_⟩
  obtain ⟨δ₁,h₁,hc⟩ := hchart N
  obtain ⟨δ₂,h₂,ht⟩ := hturn N
  obtain ⟨δ₃,h₃,hb⟩ := hclosed N
  let δ := min δ₁ (min δ₂ δ₃)
  have hδ : 0 < δ := lt_min h₁ (lt_min h₂ h₃)
  have hd : δ ≤ δ₂ := (min_le_right ..).trans (min_le_left ..)
  have hd' : δ ≤ δ₃ := (min_le_right ..).trans (min_le_right ..)
  refine ⟨δ,hδ,?_⟩
  intro V E _ _ _ R P A f hf he hi hx U hU htrial s hs o hD
  have hU' := h₀.trans hU
  have hg := hgain U hU
  have hw := hc hδ (min_le_left ..) R P A hi s hs o hD
  have hp := hsmall hs hf he
  obtain ⟨hq,hm'⟩ := htrial s hs o hD
  have hrow := hw.row (by omega) hU' hf.le hp.row hx hq
  refine ⟨first hrow hp.first,?_⟩
  intro l hl hl' y hy
  obtain ⟨hl₁,hl₂⟩ := max_le_iff.mp hl
  have hb' := hb R P hs hl' hl₂ ((hi.restrict hD).mono hδ hd') hθ hθ' hU' hg hm' y
  have hwindow := hw.window hy hl' hU' (hH.trans hg) hf.le hp.square hq hb'
  refine hwindow.reduce (by omega) ho (zero_le_one.trans hK) (zero_le_one.trans hC)
    hQ hp.field ?_
  subst s
  exact ht hδ hd R P hl₁ hs (hi.restrict hD) hrow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average
