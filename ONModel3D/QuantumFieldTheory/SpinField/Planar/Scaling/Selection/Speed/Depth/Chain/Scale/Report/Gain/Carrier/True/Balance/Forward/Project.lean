module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Forward.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Terms
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! Symmetrize the transported raw variation, then insert the prescribed symmetric input using its carried shift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory Reference UniqueCFT.Report
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Meet.Restart.Layer (translate)
open Recovery.Letter (Word)
open Tier (Route Slim lo)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Feedback (summed)
open Real (exp)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {P : Precision} {i j k n s N I : ℕ} {c d D : ℝ}
    {m : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {p' q' : Letters A}
    {hp' : ∀ S x, 0 < entries p' S x} {hq' : ∀ S x, 0 < entries q' S x}
    {f f' g g' : ∀ i, Word A i → ℝ} {b : ℝ}
open Recovery.Letter.Restart.Symmetry (Group3)
open Tier (Symmetric Respects average)
variable {hh : Homogeneous p} {X Y : Hilbert p} {β : Group3 →* Equiv.Perm A} {ε ξ : ℝ}

open Spin.Drive (Calibrated)
open Meet.Reading (positive)
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update

variable [Nonempty A] {κ e R T : ℝ} {H : ∀ n, Word A n → ℝ}

theorem ApproxShifts.inject {h : Homogeneous q} {h' : Homogeneous q'} {ht : K.push q = q'}
    {V W : Hilbert q} {V' Z : Hilbert q'}
    (hv : ApproxShifts h' hq' k d D ε (V' - advance h hq ht V - Z))
    (hs : Couple.Shifts h' k b T (advance h hq ht (V-W))) (hk : 2 ≤ k)
    (hb : 0 < b) :
    ApproxShifts h' hq' k (min d b) (D+2*T) ε (V' - advance h hq ht W - Z) := by
  obtain ⟨a,B,hB,he⟩ := hv
  obtain ⟨c,C,hC,hs⟩ := hs
  refine ⟨a+c,fun u => B u + summed q' (C u),fun u => ?_,?_⟩
  · exact ((hB u).mono (min_le_left _ _) le_rfl).add (by omega)
      ((slim_layers hq' hk hb (hC u)).mono (min_le_right _ _) le_rfl)
  have hf : flow h' (fun u => B u + summed q' (C u)) =
      flow h' B + flow h' (fun u => summed q' (C u)) := by
    rw [flow,flow,flow,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by rw [map_add,add_sub_add_comm]
  change advance h hq ht (V-W) = c • (Hilbert.tests q').one + flow h' (fun u => summed q' (C u)) at hs
  rw [map_sub] at hs
  rw [hf,add_smul,add_add_add_comm (a • _),← hs]
  convert he using 1
  abel

theorem project_forward (hκ : 0 < κ) (hc : Meet.Mixing.Interior K)
    (hK : Respects β K) (hk : 1 ≤ k) (hi : k ≤ I) (hd : 0 < d) (he : 0 < e)
    (hp : Calibrated β κ I d D p f) (hp' : Calibrated β κ I d D p' f')
    (hq : Calibrated β κ I d D q g) (hq' : Calibrated β κ I d D q' g')
    (ht : K.push q = q') (hH : Invariant β H) (n N : ℕ)
    (h : ApproxShifts hq'.homogeneous (positive hq'.lower hκ) (2*k) e R ε
      (summed q' (Relative.variation p' q' f' g') -
        advance hq.homogeneous (positive hq.lower hκ) ht (summed q (Relative.variation p q f g)) -
        ∑ i ∈ Ico 1 n, (Hilbert.tests q').expand (box N)
          (potential hc (positive hq.lower hκ) N i H))) :
    ApproxShifts hq'.homogeneous (positive hq'.lower hκ) (2*k)
      (e/2) (2*(R*exp e*(1-exp (-(e/2)))⁻¹)) ε
      (summed q' (Relative.variation p' q' (average β f') (average β g')) -
        advance hq.homogeneous (positive hq.lower hκ) ht
          (summed q (Relative.variation p q (average β f) (average β g))) -
        ∑ i ∈ Ico 1 n, (Hilbert.tests q').expand (box N)
          (potential hc (positive hq.lower hκ) N i H)) := by
  have h₁ := positive hp.lower hκ
  have h₂ := positive hq.lower hκ
  have h₃ := positive hp'.lower hκ
  have h₄ := positive hq'.lower hκ
  have hv := Tier.variation_decays h₁ h₂ (by omega : 0 < 2*I)
    hp.calibrated.decays hq.calibrated.decays
  have hv' := Tier.variation_decays h₃ h₄ (by omega : 0 < 2*I)
    hp'.calibrated.decays hq'.calibrated.decays
  have hr := h.project hk he hK hq'.symmetric
  rw [map_sub,map_sub,project_terms hc h₂ hK hq.symmetric hq'.symmetric hH,
    hq.symmetric.project_advance hK hq'.symmetric,
    hq.symmetric.project_summed hK h₂ hk hd (hv.mono (by omega) le_rfl le_rfl),
    hq'.symmetric.project_summed hK h₄ hk hd (hv'.mono (by omega) le_rfl le_rfl),
    ← Tier.variation_average hp.symmetric hq.symmetric,
    ← Tier.variation_average hp'.symmetric hq'.symmetric] at hr
  exact hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
