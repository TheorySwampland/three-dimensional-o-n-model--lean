module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe.Joined
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt.Prepared
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fix the bilinear table of a given middle graph. Its physical values keep the stronger cost estimate at every occupied exterior radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe

open Network Network.Flow Network.Flow.Mark Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open QFTInfra.Foundation (Point)
open Lens (View Away light)
open Belt (axis excess Loose)
open Real (exp log)
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ} {c : Point 2} {r R U s q ζ B : ℝ}
    {v : View F c r} {M : Model F} {J g u : Graph}
    {b : Book κ} {o : F.Tables} {l : Grade.Gain F o} {η : Wide} {C A Δ : ℝ}

structure Fixed (p : Grade.Raw l b η C A Δ) (v : View F c r) (M : Model F) (J : Graph)
    (s q U B ζ : ℝ) (hζ : 0 < ζ) : Prop where
  full : Folded.Full M J
  table : Folded.Weight M s
    (budget M s r (B * (Belt.excess F ζ q * (light M ζ hζ).price q J)) ζ)
    (joined p v M U J)
  charge : ∀ {R}, r ≤ R → ∀ {g u}, Away v M U R g → Away v M U R u →
    Loose v M.guard U true J g → Loose v M.guard U false J u →
      |Belt.joined p v J (Belt.axis M J) g u| ≤ B * exp (ζ*log (R/r)) *
        (Belt.excess F ζ q * (light M ζ hζ).price q J) *
        ((light M ζ hζ).price R g * (light M ζ hζ).price R u)

set_option maxHeartbeats 1500000 in
theorem fixed (l : Grade.Gain F o) (b : Book κ) (hf : Fit F) (he : F.ends = b.ends)
    (hu : F.protect ≤ U) (hF : Fit {F with protect := U})
    (hm : 2*(16*(F.protect*F.period)) ≤ U) (hζ : 0 < ζ) :
    ∃ e > (0:ℝ), ∀ η : Wide, η.val ≤ e → ∀ C A Δ : ℝ,
    ∃ C₀ ≥ (1:ℝ), ∃ B ≥ (1:ℝ), ∀ M : Model F, 16*(U*F.period) ≤ M.guard →
      C₀ ≤ M.cost → Mixed.Magnetic.mark l η ≤ M.mark → ζ ≤ M.loss →
      ∀ (p : Grade.Raw l b η C A Δ) {c : Point 2} {r s q : ℝ} (v : View F c r),
        0 < s → 0 < q → q ≤ 1/8 → ∀ {J}, Folded.Full M J → Fixed p v M J s q U B ζ hζ := by
  obtain ⟨e,he',hr⟩ := Belt.prepared l b hf he hu hF hm hζ
  refine ⟨e,he',?_⟩
  intro η hη C A Δ
  obtain ⟨C₀,hC,B,hB,h⟩ := hr η hη C A Δ
  refine ⟨C₀,hC,B,hB,?_⟩
  intro M hd hc ha hl p c r s q v hs hq hq' J hj
  have hp := mul_nonneg (zero_le_one.trans hB) (mul_nonneg
    (show 0 ≤ Belt.excess F ζ q from (Real.exp_pos _).le) ((light M ζ hζ).price_pos q J).le)
  refine ⟨hj,joint_price p hf hp hs hζ hl ?_,fun {_} hR {_ _} => h M hd hc ha p v hR hq hq' hj⟩
  intro g u hg hu
  have hr' : r ≤ 2 := by linarith only [v.small,Lens.margin_le F]
  exact (h M hd hc ha p v hr' hq hq' hj hg.1 hu.1 hg.2 hu.2).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe
end
