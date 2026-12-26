module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Glow

/-! The low insertions in the noise and principal drift of a column, positive/single.md (5).
The auxiliary slots on the right disappear for both the drift and the innovation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk

open MeasureTheory Finset Table.Partition Table.Partition.Series Pair
open Report (Record)

variable {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} (T : Walk μ K)
  (Q : V → Ω → ℝ) (F : Ω → ℝ) (k : Fin K) (ξ : Record K)

/-- The extra reading with its constant part subtracted. -/
def extraRead (v : Ω → ℝ) (a : Entry V) : ℝ :=
  T.single Q (fun ω => v ω * F ω) k.val ξ a - T.mean k.val ξ v * T.single Q F k.val ξ a

/-- The insertions paid by the low-order rows. -/
def lowRead (v : Ω → ℝ) (a : Entry V) : ℝ :=
  Pair.single 1 (T.responses Q k ξ v) (T.readForm Q F k.val ξ) a (blank V) +
  Pair.single 2 (T.responses Q k ξ v) (T.readForm Q F k.val ξ) a (blank V) +
  Pair.single 3 (T.reports Q k ξ) (T.readForm Q F k.val ξ) a (blank V)

/-- Noise left after removing the derivative of the column. -/
def lowGlow (v : Ω → ℝ) (a : Entry V) : ℝ :=
  (T.extraRead Q F k ξ v a - T.lowRead Q F k ξ v a) / (1 - T.drift k ξ ^ 2)

/-- The inserted drift acts on the innovation plus the cubic correction. -/
def raisedGlow : Form V :=
  T.glowForm Q F k ξ + piece true 3 (T.reports Q k ξ) * T.readForm Q F k.val ξ

theorem natural_raisedGlow : Natural (T.raisedGlow Q F k ξ) :=
  (T.natural_glow Q F k ξ).add (((T.natural_reports Q k ξ).piece true 3).mul
    (T.natural_read Q F k.val ξ))

theorem raisedGlow_eq (a : Entry V) :
    value (T.raisedGlow Q F k ξ) a (blank V) =
      value (T.glowForm Q F k ξ) a (blank V) +
        Pair.single 3 (T.reports Q k ξ) (T.readForm Q F k.val ξ) a (blank V) := by
  change (_ + _ : Series (Joint a (blank V)) ℝ) univ = _
  exact Series.add_apply _ _ _

/-- The principal drift on all positive orders. -/
def mainTrail (a : Entry V) : ℝ :=
  singles (T.reports Q k ξ) (T.raisedGlow Q F k ξ) a (blank V) +
  (1/2) * twin 2 (T.reports Q k ξ) (T.readForm Q F k.val ξ) a (blank V) -
  (1/2) * twin 3 (T.reports Q k ξ) (T.readForm Q F k.val ξ) a (blank V)

theorem mainTrail_eq {k : Fin K} {ξ : Record K} (hm : T.mass k.val ξ ≠ 0) (a : Entry V) :
    flux Table.Partition.Pure (T.reports Q k ξ a (blank V))
      (T.readForm Q F k.val ξ a (blank V)) (T.glowForm Q F k ξ a (blank V)) univ =
        T.mainTrail Q F k ξ a := by
  rw [single_flux (T.reports_empty Q hm a (blank V)),sideFlux_eq,Series.sub_apply,
    Series.add_apply,Series.add_apply,Series.add_apply,const_mul_apply,const_mul_apply]
  rfl

variable {Q F k ξ} {v : Ω → ℝ} {γ : ℝ} {z : V}

theorem glow_rise (hQ : ∀ x, Tame μ (Q x)) (hF : Tame μ F) (hv : Tame μ v)
    (hm : T.mass k.val ξ ≠ 0) (hs : ∀ ω, T.signal k ξ ω = γ * Q z ω + v ω)
    (a : Entry V) :
    T.glow Q F k ξ a = T.riseGain k ξ γ * T.single Q F k.val ξ (prepend z a) +
      T.lowGlow Q F k ξ v a := by
  have h₁ := T.read_blank hQ hF k.val ξ a
  have h₂ := T.read_blank hQ (hv.mul hF) k.val ξ a
  rw [value] at h₁ h₂
  rw [glow_blank,value,glow_front T hQ hF hv hm hs,Series.add_apply,Series.sub_apply,
    const_mul_apply,rise_single T hQ hF,adjustment,no_right,add_zero,add_mul,add_mul,add_mul,
    Series.add_apply,Series.add_apply,Series.add_apply,const_mul_apply,h₁,h₂]
  unfold riseGain lowGlow extraRead lowRead Pair.single value piece
  simp only [Pi.mul_apply]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk
end
