module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division.Posterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Use a single band test against both inner approximations. Its
pairing with the difference of the original reading and its band
projection vanishes exactly, before the tolerance goes to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division

open Filter MeasureTheory Reference Reflect.Readout
open QFTInfra.Foundation
open Recovery.Strong.Magnetic (Window info info_le record)
open Carrier.Spin (joint hidden visible letter word_measurable word_bounded word_integrable)
open scoped Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : FieldLaw 2} {U : ℕ → Sensor (Field 2) A} {q : Letters A}
open Recovery.Relay.Label (clip clip_nonneg clip_le_one measurable_clip clip_eq)
open Recovery.Separation.Transfer (product_bound)

variable {ρ : Measure (Space A)} [IsProbabilityMeasure ρ]
    {V W B : Set (Point 2)} {L R : ℕ → Set Site} {S : ℕ → Finset Site}
    {X Y : Field 2 → ℝ} {ε : ℝ} [Nonempty A]

theorem Divides.transfer (h : Divides μ q U V W B L R S)
    (hρ : Coupled μ U ρ) (hr : Restores μ U) (hm : Moments μ)
    (hx : Measurable[info V] X) (hu : ∀ ω, 0 ≤ X ω ∧ X ω ≤ 1)
    (hy : UnitTest Y) (hY : Available ρ (fun n => R n ∪ S n) Y) :
    (∫ ω, X ω * Y ω ∂μ.toMeasure) = ∫ ω, projected μ B X ω * Y ω ∂μ.toMeasure := by
  have hX : UnitTest X := ⟨hx.mono (info_le V) le_rfl,hu⟩
  have hP := projected_unit μ B X
  have h₁ := restore hρ hr hm h.left hx hu
  have h₂ := restore hρ hr hm h.middle (projected_measurable μ B X) hP.2
  apply sub_eq_zero.mp
  by_contra hn
  let d := |(∫ ω, X ω * Y ω ∂μ.toMeasure) -
    ∫ ω, projected μ B X ω * Y ω ∂μ.toMeasure| / 10
  have hd : 0 < d := div_pos (abs_pos.mpr hn) (by norm_num)
  obtain ⟨n,⟨T,f,hT,hf,hf'⟩,⟨P,p,hp,hp',hp''⟩,⟨Z,g,hZ,hg,hg'⟩,hl,hs⟩ :=
    ((h₁ d hd).and ((h₂ d hd).and ((hY d hd).and
      (h.localize.and (h.separate d hd))))).exists
  obtain ⟨r,hr',hr''⟩ := hs hZ hg
  have hf₁ := hr'' (hT.trans Set.subset_union_left) hf
  have hp₁ := hr'' (hp.trans Set.subset_union_right) hp'
  have hf₂ := (hf'.mul hg' hX hy (unit_word hf) (unit_word hg)).mean
    hρ (h.draw n) (hX.mul hy) (unit_word (hf.mul hg))
  have hp₂ := (hp''.mul hg' hP hy (unit_word hp') (unit_word hg)).mean
    hρ (h.draw n) (hP.mul hy) (unit_word (hp'.mul hg))
  have hb := posterior hρ (h.draw n) hX hr' hl (unit_word hf) (unit_word hp') hf' hp''
  have he : |(∫ ω, X ω * Y ω ∂μ.toMeasure) -
      ∫ ω, projected μ B X ω * Y ω ∂μ.toMeasure| ≤
      (d+d)+(d+((d+d)+(d+(d+d)))) := by
    rw [abs_sub_comm] at hp₁ hp₂
    exact (abs_sub_le ..).trans (add_le_add hf₂ ((abs_sub_le ..).trans (add_le_add
      hf₁ ((abs_sub_le ..).trans (add_le_add hb ((abs_sub_le ..).trans
        (add_le_add hp₁ hp₂)))))))
  unfold d at hd he
  linarith only [hd,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division
end
