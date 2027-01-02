module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Analytic.Image
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Reflection.Expense
import Mathlib.Tactic.Positivity

/-! Fix a pole and a common unit for each finite template. This fixes the distance threshold and the entire reflected series before a jet order is requested. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate

open Finset Network Network.Flow
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Selection.Letter.Period.Magnetic.Short (locations)
open Joining.Translation.Interior.Reflection (imageWord choose_pole choose_unit remote padCost)
open UniqueCFT.Rigidity.Arc (Jet)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {η : Wide} {c K B : ℝ}
    {O : Flow.Family} {p : Flow.Family → Flow.Sphere → ℝ → ℝ}
    {f : ∀ {x : Point 2} {s : Spacing}, Joining.Translation.Interior.Reflection.Units F O x s → ℝ → ℝ}
    {R L A : ℝ}

set_option maxHeartbeats 1600000

local notation "ρ" => QFTInfra.Foundation.radius

def Reflected (F : Frame κ) (p : Flow.Family → Flow.Sphere → ℝ → ℝ) (O : Flow.Family)
    (f : ∀ {x : Point 2} {s : Spacing}, Joining.Translation.Interior.Reflection.Units F O x s → ℝ → ℝ)
    (R L A : ℝ) : Prop :=
  ∃ (x : Point 2) (s : Spacing) (h : Joining.Translation.Interior.Reflection.Units F O x s),
    ∀ y : Point 2, R ≤ ρ y → y ∉ Set.range (locations O) ∧ y ≠ x ∧
      ρ (UniqueCFT.Kelvin.inv (y-x)) ≤ s.val ∧
      ∀ (n : ℕ) (l : Fin (n+1)), |remainder n l
        ((ρ (y-x))⁻¹^6 • (Probe.jet n (f h) * ((s.val^3)⁻¹ •
          Probe.jet n (p (imageWord O x s) (UniqueCFT.Kelvin.inv (y-x),s)))))| ≤
        L^n * A * (ρ y)⁻¹^6

theorem reflected_image {V : Type} {p : V → Flow.Family → Flow.Sphere → ℝ → ℝ}
    {f : V → ∀ {x : Point 2} {s : Spacing}, Joining.Translation.Interior.Reflection.Units F O x s → ℝ → ℝ} (hk : 1 ≤ K) (hb : 0 ≤ B) (hc : 0 < c)
    (hp : ∀ i, InsertionBound F G η c K B (p i)) (hf : Fit F)
    (hi : Function.Injective (locations O))
    (ha : ∀ {x : Point 2} {s : Spacing} (h : Joining.Translation.Interior.Reflection.Units F O x s), ∃ C ≥ (1:ℝ), ∀ i, Budget (f i h) C C) :
    ∃ R L A : ℝ, 1 ≤ R ∧ 1 ≤ L ∧ 0 ≤ A ∧ ∀ i, Reflected F (p i) O (f i) R L A := by
  obtain ⟨x,hx⟩ := choose_pole F O
  obtain ⟨s,hs⟩ := choose_unit hf.pos hi hx
  obtain ⟨R,hR,hy⟩ := remote O x s
  let w := imageWord O x s
  obtain ⟨C,hC,hC'⟩ := ha hs
  obtain ⟨L,A,hL,hA,hh⟩ := reflected hk hb hc hp w hs.proper.legal hC hC'
    (padCost G.ratio.val w s) (inv_pos.mpr (pow_pos s.property 3)).le
  refine ⟨R,L,A,hR,hL,hA,fun i => ⟨x,s,hs,fun y h => ?_⟩⟩
  obtain ⟨hy₁,hy₂,hy₃,hy₄⟩ := hy y h
  refine ⟨hy₁,hy₂,hy₃,?_⟩
  exact hh i (UniqueCFT.Kelvin.inv (y-x),s) (hs.price hf.one hy₃ G.ratio.val)
    (inv_pos.mpr (UniqueCFT.radius_pos_of_ne _ (sub_ne_zero.mpr hy₂))).le hy₄

theorem Reflected.mono (he : Reflected F p O f R L A)
    (hL : 1 ≤ L) (hA : 0 ≤ A) {R' L' A' : ℝ}
    (hr : R ≤ R') (hl : L ≤ L') (ha : A ≤ A') :
    Reflected F p O f R' L' A' := by
  obtain ⟨x,s,h,hh⟩ := he
  refine ⟨x,s,h,fun y hy => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hh y (hr.trans hy)
  refine ⟨h₁,h₂,h₃,fun n j => (h₄ n j).trans ?_⟩
  have ht := zero_le_one.trans hL
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ ht hl n) ha hA (pow_nonneg (ht.trans hl) _)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate
end
