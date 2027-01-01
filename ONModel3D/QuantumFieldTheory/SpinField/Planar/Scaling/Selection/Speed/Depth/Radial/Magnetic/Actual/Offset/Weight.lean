module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Family
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Spend a small fraction of the agreed growth rate to remove
the time weight on each strip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset

open Filter Asymptotics Reference MeasureTheory NonGaussian
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Update.Ring (Step Physical)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Meet.Reading (positive)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m B n t k d a j : ℕ} {K : Channel (width m) A} {q : ℕ → ℕ → Letters A}
    {ν : ProbabilityMeasure Ω} {hc : Meet.Mixing.Interior K} {κ η ε δ : ℝ}
    {l : Filter ℕ} {R S L : ℕ → ℕ} {hq : ∀ s i, Lower (q s i) κ} {hκ : 0 < κ}

open Integrability (Strong Fine Rows)
open Meet.Green (discount discount_pos)
open Update.Dual (Priced reading)
open Update.Ring (input)
open Chain.Scale.Report.Gain.Carrier (Decays)

variable [NormedAddCommGroup X] {V W : Rows A X S} {p : ℕ → ℕ → Letters A}
    {u : ℕ} {hν : IsFreeBoundaryState betaChi ν}

theorem tilt (B : ℕ) (hδ : 0 < δ) :
    ∃ γ > (0:ℝ), ∀ C : ℝ, 0 ≤ C → ∀ᶠ L : ℕ in atTop,
      ∀ o i : ℕ, Near B L o i → C*discount γ (i-o) ≤ gain δ L := by
  let γ := δ/2/((B:ℝ)+1)
  have hγ : 0 < γ := by unfold γ; positivity
  refine ⟨γ,hγ,fun C hC => ?_⟩
  filter_upwards [gain_later C (half_lt_self hδ)] with L h o i hi
  have hu : (((i:ℤ)-o).natAbs:ℝ) ≤ ((B:ℝ)+1)*L := by
    unfold Near at hi
    exact_mod_cast (show ((i:ℤ)-o).natAbs ≤ (B+1)*L by rw [add_mul,one_mul]; omega)
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC).trans h
  exact (mul_le_mul_of_nonneg_left hu hγ.le).trans_eq (by
    rw [← mul_assoc,show γ*((B:ℝ)+1) = δ/2 from div_mul_cancel₀ _ (by positivity)])

theorem strip (hw : Frame l L R S q hκ hc hν η)
    {N : ℕ → ℕ} (hn : ∀ s, 2*R s ≤ N s)
    (h : Strong l R N p V) :
    ∃ u : ℕ, ∀ t : ℕ, ∃ k a : ℕ, 2 ≤ k ∧ ∀ B : ℕ, ∀ δ > (0:ℝ), ∀ᶠ s in l,
      ∀ x, ‖x‖ ≤ 1 → ∀ i, Near B (L s) (R s) i →
        Fine (p s i) k a t u (gain δ (L s)) (V s x i) := by
  obtain ⟨u,h⟩ := h
  refine ⟨u,fun t => ?_⟩
  obtain ⟨k,a,hk,h⟩ := h t
  refine ⟨k,a,hk,fun B δ hδ => ?_⟩
  obtain ⟨γ,hγ,he⟩ := tilt B hδ
  obtain ⟨C,hC,h⟩ := h γ hγ
  filter_upwards [h,hw.time B,hw.top.eventually (he C hC.le)] with s hs ht he x hx i hi
  exact (hs x hx i ((ht i hi).trans_le (hn s))).mono (mul_pos hC (discount_pos ..)).le
    le_rfl le_rfl le_rfl (he _ _ hi)

theorem rough (hw : Frame l L R S q hκ hc hν η)
    (h : Strong l R (fun s => 2*R s) p V) :
    ∃ k a : ℕ, 2 ≤ k ∧ ∀ B : ℕ, ∀ᶠ s in l,
      ∀ x, ‖x‖ ≤ 1 → ∀ i, Near B (L s) (R s) i →
        Priced (p s i) k a (gain 1 (L s)) (V s x i) := by
  obtain ⟨_,g⟩ := strip hw (fun _ => le_rfl) h
  obtain ⟨k,a,hk,h⟩ := g 0
  refine ⟨k,a,hk,fun B => ?_⟩
  filter_upwards [h B 1 one_pos] with s hs x hx i hi
  exact (hs x hx i hi).priced (by omega)

theorem field (hw : Frame l L R S q hκ hc hν η)
    {U : Jet.Panel A X S} (h : Jet.Tame l R q p U) (k : ℕ) (hk : 2 ≤ k) :
    ∃ d > (0:ℝ), ∀ B : ℕ, ∀ δ > (0:ℝ), ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 →
      ∀ i, Near B (L s) (R s) i →
        Decays (q s i) k d (gain δ (L s)) (U s x i).1 := by
  obtain ⟨_,_,_,g⟩ := h
  obtain ⟨d,hd,h⟩ := g k hk
  refine ⟨d,hd,fun B δ hδ => ?_⟩
  obtain ⟨γ,hγ,he⟩ := tilt B hδ
  obtain ⟨C,hC,h⟩ := h γ hγ
  filter_upwards [h,hw.time B,hw.top.eventually (he C hC.le)] with s hs ht he x hx i hi
  exact (hs x hx i (ht _ hi)).field.mono le_rfl le_rfl (he _ _ hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset
end
