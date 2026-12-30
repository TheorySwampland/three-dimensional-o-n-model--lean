module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Opening.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Opening.Window
import Mathlib.Tactic.Positivity

/-! Transfer the comparison to every translated
sample in the logarithmic window. The resulting spatial exponent
does not depend on the requested moment order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Opening

open Filter MeasureTheory Reference Real
open Recovery.Letter (Word)
open Carrier.Tier (Route)
open Meet (PositiveScale)
open scoped Topology Classical

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {b m a k M : ℕ}
    {r : Route A (Word A b)} {η κ α D c L σ B C d x J γ y v ε : ℝ} {e : A ≃ A}
    {p q : ℕ → ℤ → Letters A} {l : Filter ℕ} {w : ℕ → ℝ}

def Rings (l : Filter ℕ) (w : ℕ → ℝ) (m : ℕ) (p q : ℕ → ℤ → Letters A)
    (σ y v ε : ℝ) (M a : ℕ) : Prop :=
  ∀ B > (0:ℝ), ∃ C > (0:ℝ), ∀ L : ℝ,
    ∀ᶠ s in sample l w m L, near p q a C s →
      ∀ j : ℤ, (j.natAbs:ℝ) ≤ B*(1-log s.2) →
        Cleared (p s.1.1 (s.1.2.val+j)) (q s.1.1 (s.1.2.val+j)) M ((√s.2)^σ) y v ε

theorem compare (hw : PositiveScale l w) (hσ : σ ∈ Set.Ioc (0:ℝ) 1)
    (hy : 0 < y) (hε : 0 < ε) (hM : 1 ≤ M)
    (hu : Access ν r η κ α D e l w m p q) (hr : Rings l w m p q σ y v ε M a)
    (hs : Success ν r η κ α D e γ y v ε M k a) (hB : 0 < B) :
    ∃ C > (0:ℝ), ∀ L : ℝ, ∀ᶠ s in sample l w m L, near p q a C s →
      ∀ j : ℤ, (j.natAbs:ℝ) ≤ B*(1-log s.2) →
        strong k 4 p q s.1.1 (s.1.2.val+j) ≤ s.2^(σ*exponent γ y/64) := by
  obtain ⟨C,hC,h⟩ := hs
  obtain ⟨E,hE,hf⟩ := hr (B+C) (add_pos hB hC)
  have hb := add_pos hB hC
  have hM' : 0 < (M:ℝ) := Nat.cast_pos.mpr hM
  refine ⟨max E (B+C),hE.trans_le (le_max_left _ _),fun L => ?_⟩
  have hi := hu σ hσ (ε/40) (by positivity) ((Trace.quota M:ℝ)+1) (by positivity) _ hb L
  have ho := hu σ hσ (y/2) (half_pos hy) (5*(M:ℝ)) (by positivity) _ hb L
  have ht := Gain.radius hw m L
  filter_upwards [hi,ho,hf L,ht.pos,ht.zero.eventually_le_const one_pos,
    (small hw hσ.1 m L).eventually h] with s h₁ h₂ h₃ hx hx' hc hnear j hj
  obtain ⟨K,hK,hk⟩ := hc
  obtain ⟨hd,hl⟩ := span hx hx' hσ
  have hw' := zero_le_one.trans (Trace.log_large hx hx')
  have hK' := hK.trans (mul_le_mul_of_nonneg_left hl hC.le)
  have hj' := hj.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC.le) hw')
  have hK'' := hK'.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB.le) hw')
  have hh : near p q a E s := fun _ hz => hnear _ (hz.trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hw'))
  have ht' := hk _ _ (h₁ _ hj' _ hK'') (h₂ _ hj' _ hK'')
    (fun i hi => (hnear _ ((shift_bound hi hj hK').trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hw'))).trans hd)
    (fun i hi => h₃ hh _ (shift_bound hi hj hK'))
  simpa only [chain,Nat.cast_zero,Int.add_zero,strong,power hx] using ht'

theorem result (hw : PositiveScale l w) (hu : Access ν r η κ α D e l w m p q)
    (ht : Reflect.ThinWindow l w m p q) (hγ : 2 < γ) (hγ' : γ < 3)
    (hc : ∀ {y v ε : ℝ} {M a : ℕ}, Geometry γ y v → 0 < ε → 1 ≤ M → 4 ≤ a →
      Covers ν r η κ α D y v ε M a)
    (hwash : ∀ {y v ε : ℝ} {M t : ℕ}, Geometry γ y v → Orders γ y M t ε →
      Wash ν e γ y v ε M t) :
    ∃ τ > (0:ℝ), Initial l w m p q τ := by
  obtain ⟨σ,hσ,y₀,hy₀,h⟩ := ht
  obtain ⟨y,v,hy,g⟩ := geometry hγ hγ' hy₀
  refine ⟨σ*exponent γ y/64,div_pos (mul_pos hσ.1 g.pos) (by norm_num),?_⟩
  intro k hk B hB a ha
  let M := 4*k+16
  have hM : 1 ≤ M := by unfold M; omega
  obtain ⟨t,ε,hs⟩ := g.orders hM
  have hr : Rings l w m p q σ y v ε M a :=
    fun B hB => h y v ε g.positive hy g.width g.narrow hs.loss M hM B hB a ha
  exact compare hw hσ g.positive hs.loss hM hu hr
    (success g hs hk le_rfl (hc g hs.loss hM ha) (hwash g hs)) hB

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Opening
end
