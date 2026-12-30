module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Survey.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Trail
import Mathlib.Tactic.Linarith

/-! Concentration of the main letter permits an arbitrary
auxiliary experiment on the same word. The cost is independent of
the auxiliary alphabet and is paid once for the whole word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Survey

open MeasureTheory StatisticalMechanics
open Recovery.Layer.Match.Draw (variation variation_triangle variation_bind)
open Recovery.Letter (Sensor)
open Carrier.Tier (coarse)
open UniqueCFT.Report (Law)
open Lookup.Single (Near)

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {L : ℕ}
    {P : Sensor A 0 L} {K : A → Law B} {U : Sensor B 0 L} {δ ε : ℝ}

def Quiet (δ : ℝ) (P : Sensor A 0 L) (K : A → Law B) : Prop :=
  ∀ σ i, ∃ q : Law B, (P.read σ i).mean (fun a => variation (K a) q) ≤ δ/2

theorem fluctuation (p : Law A) (q : Law B)
    (h : p.mean (fun a => variation (K a) q) ≤ δ/2) :
    p.mean (fun a => variation (K a) (p.bind K)) ≤ δ := by
  have hh := p.mean_mono (fun a => variation_triangle (K a) q (p.bind K))
  rw [p.mean_add,p.mean_const] at hh
  have hx : variation q (p.bind K) = variation (p.bind K) q :=
    Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _
  rw [hx] at hh
  exact hh.trans ((add_le_add h ((variation_bind ..).trans h)).trans_eq (add_halves δ))

private theorem constant_pair (p : Law A) (q : Law B) (H : A → Law C) :
    p.bind (fun a => q.pair (H a)) = q.pair (p.bind H) := by
  ext b
  exact p.mean_const_mul _ _

theorem Quiet.independent (h : Quiet δ P K) (H : A → Law C) :
    Near δ (Carrier.Tier.pair P K H) ((coarse P K).pair (coarse P H)) := by
  intro π i _
  refine (integral_mono (((Carrier.Tier.pair P K H).distance_test _ i).integrable π.toMeasure)
    (integrable_const δ) (fun σ => ?_)).trans_eq ?_
  · obtain ⟨q,hq⟩ := h σ i
    let p := P.read σ i
    change variation (p.bind fun a => (K a).pair (H a)) ((p.bind K).pair (p.bind H)) ≤ δ
    rw [← constant_pair]
    refine (compare ..).trans ((p.mean_mono ?_).trans (fluctuation p q hq))
    intro a
    refine (Recovery.Letter.Tag.distance_pair _ _ _ _).trans ?_
    simp only [sub_self,abs_zero,Finset.sum_const_zero,add_zero]
    exact le_rfl
  rw [integral_const,probReal_univ,one_smul]

theorem Quiet.replace (h : Quiet δ P K) (hu : Near ε (coarse P K) U) (H : A → Law C) :
    Near (δ+ε) (Carrier.Tier.pair P K H) (U.pair (coarse P H)) := by
  refine triangle (h.independent H) ?_
  exact Near.mono (pair hu (Near.refl (coarse P H) (le_refl (0:ℝ)))) (add_zero ε).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Survey
end
