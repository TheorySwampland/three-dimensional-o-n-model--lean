module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Stride

/-! After cubic normalization, a remote limit of zero forces the whole finite band to vanish on that test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open Recovery.Local (Window Margin)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q v s b : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a c : Spacing}

open Flow.Slot (scale Room)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Recovery.Local.Point (pointMap pointMap_apply)
open Recovery.Local.Grid (selected point)
open Mark.Book (Remote)

variable {η : Wide} {γ : ℝ} {j : ℕ} {r : Room F q η γ}
    {P : Probes n F q} {Q : Probes n F u} {R : Family → Jet ℂ n}
    {V I : Values n (Mass F q)}
    {A : ℕ → Values n (Mass F q) →L[ℝ] Values n (Mass F q)}
    {h₀ : 0 ≤ q} {h : Window F q u k S a}


open Filter
open Localized (kill normalized_zero)

def Determines (P : Probes n F q) : Prop :=
  ∀ X : Values n (Mass F q),
    (∀ O, Mark.Exterior O → Remote F O → pair (P O) X = 0) →
    ∀ O, Remote F O → pair (P O) X = 0

structure SpectrumBound (r : Room F q η γ) (P : Probes n F q)
    (A : ℕ → Values n (Mass F q) →L[ℝ] Values n (Mass F q))
    (l : List ℝ) (C β : ℝ) : Prop where
  larger : F.ratio.val^3 < β
  bound : ∀ d : ℕ, ‖A d‖ ≤ C * (β⁻¹)^d
  roots : ∀ c ∈ l, (F.ratio.val^3)⁻¹ ≤ c
  annihilate : ∀ X : Values n (Mass F q), ∀ O, Remote F O →
    ∀ L : Module.Dual ℝ (Jet ℂ n),
      kill l (fun d => L (pair (P O) (shrinkJet r d X - A d X))) = 0

variable {l : List ℝ} {C β : ℝ} (hs : SpectrumBound r P A l C β)

include hs in
theorem remainder_limit (X : Values n (Mass F q)) :
    Tendsto (fun d => (F.ratio.val^3)^d • (A d X)) atTop (𝓝 0) := by
  have h₀ := pow_pos F.ratio.property 3
  have hb := h₀.trans hs.larger
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos h₀ hb).le
    ((div_lt_one hb).mpr hs.larger)
  have he := ht.const_mul (C * ‖X‖)
  rw [mul_zero] at he
  refine squeeze_zero_norm (fun d => ?_) he
  rw [norm_smul_of_nonneg (pow_pos h₀ _).le]
  refine (mul_le_mul_of_nonneg_left (((A d).le_opNorm X).trans
    (mul_le_mul_of_nonneg_right (hs.bound d) (norm_nonneg X))) (pow_pos h₀ _).le).trans_eq ?_
  rw [div_eq_mul_inv,mul_pow]
  ring

include hs in
theorem remote_vanish (hh : Determines P) (X : Values n (Mass F q))
    (ht : ∀ O, Mark.Exterior O → Remote F O → ∀ L : Module.Dual ℝ (Jet ℂ n),
      Tendsto (fun d => (F.ratio.val^3)^d * L (pair (P O) (shrinkJet r d X))) atTop (𝓝 0))
    (d : ℕ) (O : Family) (ho : Remote F O) :
    pair (P O) (shrinkJet r d X) = pair (P O) (A d X) := by
  rw [← sub_eq_zero,← pair_sub]
  refine hh _ (fun w hw hr => ?_) O ho
  rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro L
  have h₀ := pow_pos F.ratio.property 3
  have he := ((Recovery.probe (P w) L).continuous.tendsto _).comp (remainder_limit hs X)
  rw [map_zero] at he
  simp only [Function.comp_def,map_smul,smul_eq_mul,Recovery.probe_apply] at he
  have hu := (ht w hw hr L).sub he
  simp only [sub_zero] at hu
  have h := hs.annihilate X w hr L
  have hv := normalized_zero h₀ hs.roots h (d := 1) one_pos (by
    simp only [one_mul,pair_sub,map_sub,mul_sub]
    exact hu)
  exact congrFun hv d


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
