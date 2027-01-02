module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded.Compare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose a tested bilinear form on the common pressure algebra. Its atoms are exactly the physical two-sided reading, with the occupied-radius estimate on every admissible pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe

open Network Network.Flow Network.Flow.Mark Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Spherical.Pressure.Convolution (project)
open QFTInfra.Foundation (Point)
open Lens (View Away light linked)
open Real (exp log)
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ} {c : Point 2} {r R U s ζ B : ℝ}
    {v : View F c r} {M : Model F} {b : Book κ} {o : F.Tables} {l : Grade.Gain F o}
    {η : Wide} {C A Δ : ℝ} {p : Grade.Raw l b η C A Δ}

structure Account (p : Grade.Raw l b η C A Δ) (v : View F c r)
    (M : Model F) (s U B ζ : ℝ) (hζ : 0 < ζ) : Prop where
  table : Folded.Weight M s (budget M s r B ζ) (outside p v M U)
  charge : ∀ {R}, r ≤ R → ∀ {g u}, Away v M U R g → Away v M U R u →
    |linked p v g u| ≤ B * exp (ζ*log (R/r)) *
      ((light M ζ hζ).price R g * (light M ζ hζ).price R u)

namespace Account

variable {hζ : 0 < ζ} (a : Account p v M s U B ζ hζ) {g u : Graph}

theorem point (hg : Away v M U R g) (hu : Away v M U R u) :
    a.table.pair (project M s (M.raw s g)) (project M s (M.raw s u)) = linked p v g u :=
  (a.table.point g u).trans (take p hg hu)

theorem bound (hR : r ≤ R) (hg : Away v M U R g) (hu : Away v M U R u) :
    |a.table.pair (project M s (M.raw s g)) (project M s (M.raw s u))| ≤
      B * exp (ζ*log (R/r)) *
        ((light M ζ hζ).price R g * (light M ζ hζ).price R u) := by
  rw [a.point hg hu]
  exact a.charge hR hg hu

end Account

theorem accounts (l : Grade.Gain F o) (b : Book κ)
    (hf : Fit F) (he : F.ends = b.ends) (hu : F.protect ≤ U)
    (hF : Fit {F with protect := U}) (hm : 2*(16*(F.protect*F.period)) ≤ U)
    (hζ : 0 < ζ) :
    ∃ e > (0:ℝ), ∀ η : Wide, η.val ≤ e → ∀ C A Δ : ℝ,
    ∃ C₀ ≥ (1:ℝ), ∃ B ≥ (1:ℝ), ∀ M : Model F, 16*(U*F.period) ≤ M.guard →
      C₀ ≤ M.cost → Mixed.Magnetic.mark l η ≤ M.mark → ζ ≤ M.loss →
      ∀ (p : Grade.Raw l b η C A Δ) {c : Point 2} {r s : ℝ} (v : View F c r),
        0 < s → Account p v M s U B ζ hζ := by
  obtain ⟨e,he',hr⟩ := Lens.prepared l b hf he hu hF hm hζ
  refine ⟨e,he',?_⟩
  intro η hη C A Δ
  obtain ⟨C₀,hC,B,hB,h⟩ := hr η hη C A Δ
  refine ⟨C₀,hC,B,hB,?_⟩
  intro M hd hc ha hl p c r s v hs
  have hr' : r ≤ 2 := by linarith only [v.small,Lens.margin_le F]
  refine ⟨price p hf (zero_le_one.trans hB) hs hζ hl (h M hd hc ha p v hr'),?_⟩
  intro R hR
  exact h M hd hc ha p v hR

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe
end
