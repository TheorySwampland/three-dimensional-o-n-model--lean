module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Cut.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Sized
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! At a single ready slot, both inverse bounds follow from the two independent physical realizations. Only the readouts of their ordinary words are compared. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Gate

open Filter Finset Real WordJet PowerSeries
open Meet.Graph (Entries)
open Cut.Wall (feeAt fee_ge_one cost)
open Network Network.Diagram
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready Suitable Margin)
open Contact (Words Initial Controlled Valid Realization fill wall form code)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ}
    {b : Book κ} {t : F.Tone}
    {L j k : ℕ} {H K M ε δ c K' : ℝ} {p : Read.Budget k}
    {r r' : Realization b t} {f g : Words t → Direction}

def limit (κ : Type) [Fintype κ] (L : ℕ) (H K K' : ℝ) :=
  max (2*K) (max K' (max 8 (price κ L H K K')))

theorem limit_one (κ : Type) [Fintype κ] (L : ℕ) (H K K' : ℝ) :
    1 ≤ limit κ L H K K' :=
  (by norm_num : (1:ℝ) ≤ 8).trans (((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..))

structure Fits (p : Read.Budget k) (κ : Type) [Fintype κ] (L : ℕ) (H K M : ℝ) : Prop where
  nonneg : 0 ≤ p.radius
  small : p.radius ≤ 1
  scale : p.radius*M*feeAt κ L H K ≤ 1

variable (hs : Fits p κ L H K M) (hK : 1 ≤ K) (hM : 0 ≤ M)

include hs hK hM in
theorem shrink (hi : Initial b t ε j r f K δ) (hf : Controlled t ε j k f K M)
    (w : Words t) (hw : Ready ε t j w) :
    testNorm k p.radius (f w) ≤ 2*K^(w.card+1) := by
  have h₁ := test_positive hs.nonneg hs.small k (f w)
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (hf w hw) hs.nonneg)
  have h₃ := (le_mul_of_one_le_right (mul_nonneg hs.nonneg hM) (fee_ge_one L H hK)).trans hs.scale
  rw [← mul_assoc] at h₂
  refine (sub_add_bound (testNorm k p.radius) (f w) (C (coeff 0 (f w)))).trans ?_
  rw [testNorm,radius_C,realNorm_eq,two_mul]
  exact add_le_add (h₂.trans (mul_le_of_le_one_left
    (pow_nonneg (zero_le_one.trans hK) _) h₃)) (hi.source w hw)

variable (hw : (b.scheme (form t)).Bounded L H) (hK' : 1 ≤ K')
    (hd : 0 ≤ δ) (hfee : δ*feeAt κ L H K ≤ 1)
    (hi : Initial b t ε j r f K δ) (hi' : Initial b t ε j r' g K δ)
    (hf : Controlled t ε j k f K M) (hg : Controlled t ε j k g K M)
    (he : ∀ w, Ready ε t j w → |Read.value k p.t (f w)-Read.value k p.t (g w)| ≤ p.E*K'^(w.card+1))

include hs hK hM hw hK' hd hfee hi hi' hf hg he in
set_option maxHeartbeats 1400000 in
theorem slot (z : Contact.Slot t) (hz : Suitable ε b.base b.inner b.outer t j z) :
    let a := limit κ L H K K'
    testNorm k p.radius (fill b t f z) ≤ a^Cut.length z ∧
    testNorm k p.radius (fill b t g z) ≤ a^Cut.length z ∧
    |Read.value k p.t (fill b t f z)-Read.value k p.t (fill b t g z)| ≤ p.E*a^Cut.length z := by
  intro a
  rcases z with w | ⟨i,l,x,y⟩
  · have h₀ := zero_le_one.trans hK
    have hx : 2*K^(w.card+1) ≤ a^(w.card+1) := by
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity : 0 ≤ 2*K) (le_max_left ..) _)
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (Nat.succ_ne_zero _))
        (pow_nonneg h₀ _)
    exact ⟨(shrink hs hK hM hi hf w hz).trans hx,(shrink hs hK hM hi' hg w hz).trans hx,
      (he w hz).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hK')
        ((le_max_left ..).trans (le_max_right ..)) _) p.nonneg)⟩
  obtain ⟨hl,hv⟩ := hz
  have h₁ := (hi.stable hw hK hd hfee hl hv).1
  have h₂ := (hi'.stable hw hK hd hfee hl hv).1
  have hh := hw i l hl
  have u := at_radius (p := p) hh h₁ hK hM hs.nonneg hs.small hs.scale (fun i j z => hf _ (hv i j z))
  have v := at_radius (p := p) hh h₂ hK hM hs.nonneg hs.small hs.scale (fun i j z => hg _ (hv i j z))
  have h₃ := change (p := p) hK' hh h₁ h₂ hK
    (fun i j z => shrink hs hK hM hi hf _ (hv i j z))
    (fun i j z => shrink hs hK hM hi' hg _ (hv i j z)) u v (fun i j z => he _ (hv i j z))
  have h₄ : 8 ≤ a := ((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..)
  have h₅ : price κ L H K K' ≤ a := ((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..)
  rw [Cut.length,pow_one]
  exact ⟨(u x y).trans h₄,(v x y).trans h₄,(h₃ x y).trans (mul_le_mul_of_nonneg_left h₅ p.nonneg)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Gate
end
