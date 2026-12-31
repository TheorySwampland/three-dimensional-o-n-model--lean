module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Charge

/-! Variable starting and ending algebras can be sandwiched by one increasing function. No regularity of the choice of layers is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open Strong.Opening (chain flip)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x : H}
    {D E W : VonNeumannAlgebra H} {I : Set ℝ} {d B : ℝ}
    {L R : ℝ → VonNeumannAlgebra H}

structure Ordered (D E : VonNeumannAlgebra H) (I : Set ℝ) (d : ℝ)
    (L R : ℝ → VonNeumannAlgebra H) : Prop where
  base : ∀ r ∈ I, D ≤ L r
  layer : ∀ r ∈ I, L r ≤ R r
  top : ∀ r ∈ I, R r ≤ E
  next : ∀ r ∈ I, ∀ s ∈ I, r+d ≤ s → R r ≤ L s

theorem Ordered.envelope (h : Ordered D E I d L R) (v : Vacuum x)
    (hw : Approximable W) (he : Apart E W) (hb : 0 ≤ B)
    (hp : chargeAt x D E W ≤ ENNReal.ofReal B) :
    ∃ g : ℝ → ℝ, Monotone g ∧ (∀ r, g r ∈ Icc (0:ℝ) B) ∧
      ∀ r ∈ I, chargeAt x (L r) (R r) W ≤ ENNReal.ofReal (g (r+d) - g r) := by
  let F (r : ℝ) := ⨆ t : ℝ, ⨆ _ : t ∈ I ∧ t+d ≤ r, chargeAt x D (R t) W
  have hm : Monotone F := by
    intro r s hrs
    exact iSup₂_le fun t ht => le_iSup₂_of_le t ⟨ht.1,ht.2.trans hrs⟩ le_rfl
  have hu (r : ℝ) : F r ≤ ENNReal.ofReal B := by
    refine iSup₂_le fun t ht => le_trans ?_ hp
    exact chargeAt_le_of_interval v.unit le_rfl (h.top t ht.1)
      (he.mono (((h.base t ht.1).trans (h.layer t ht.1)).trans (h.top t ht.1)) le_rfl) he
  have hf (r : ℝ) := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hu r)
  refine ⟨fun r => (F r).toReal,fun _ s hrs => ENNReal.toReal_mono (hf s) (hm hrs),
    fun r => ⟨ENNReal.toReal_nonneg,(ENNReal.toReal_mono ENNReal.ofReal_ne_top (hu r)).trans_eq
      (ENNReal.toReal_ofReal hb)⟩,?_⟩
  intro r hr
  have hw' := he.mono (h.top r hr) le_rfl
  have hl : F r ≤ chargeAt x D (L r) W := by
    refine iSup₂_le fun t ht => chargeAt_le_of_interval v.unit le_rfl (h.next t ht.1 r hr ht.2)
      ?_ (hw'.mono (h.layer r hr) le_rfl)
    exact hw'.mono ((h.base r hr).trans (h.layer r hr)) le_rfl
  have ht : F r + chargeAt x (L r) (R r) W ≤ F (r+d) := by
    refine (add_le_add hl le_rfl).trans ?_
    rw [← chain v hw (h.base r hr) (h.layer r hr) hw']
    exact le_iSup₂_of_le r ⟨hr,le_rfl⟩ le_rfl
  have hn := ne_top_of_le_ne_top (hf (r+d)) ((le_add_left le_rfl).trans ht)
  have hh := ENNReal.toReal_mono (hf (r+d)) ht
  rw [ENNReal.toReal_add (hf r) hn] at hh
  exact (ENNReal.ofReal_toReal hn).symm.le.trans
    (ENNReal.ofReal_le_ofReal (le_sub_iff_add_le'.mpr hh))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
