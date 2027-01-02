module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Estimate.Clamp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Evaluate an occupied exterior through all tested linear forms. A single bound follows the measure when its native scale changes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Estimate

open Network Network.Flow Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Registration.Patch (union)
open Spherical.Pressure.Convolution
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {r s B C D K : ℝ}
    {P Q R : Graph → Prop} {U V W : Graph → ℝ} {x y : Space M r}

def atom (M : Model F) (r : ℝ) (g : Graph) := project M r (M.raw r g)

structure Paid (M : Model F) (r : ℝ) (P : Graph → Prop) (U : Graph → ℝ)
    (B : ℝ) (x : Space M r) : Prop where
  nonneg : 0 ≤ B
  test : ∀ φ : Space M r →ₗ[ℝ] ℝ, Tested (fun t => φ (project M r t)) →
    ∀ K : ℝ, 0 ≤ K → (∀ g, P g → |φ (atom M r g)| ≤ K * U g) → |φ x| ≤ K * B

theorem paid (M : Model F) (r : ℝ) (hs : 0 < s) {v : N Graph}
    (hv : Carried P v) :
    Paid M r P (M.price s) ‖v‖ (lift M hs r v) := by
  refine ⟨norm_nonneg _,?_⟩
  intro φ hφ K hK he
  have ht : Tested (fun z => φ (lift M hs r z)) := by
    obtain ⟨T,hT⟩ := hφ
    obtain ⟨T',hT'⟩ := reprice_pull M hs r T
    exact ⟨T',fun z => (hT _).trans (hT' z)⟩
  refine limit (f := fun z => φ (lift M hs r z)) hv ht M s hK ?_
  intro g hg
  rw [lift_raw_eq]
  exact he g hg

theorem Paid.raise (hx : Paid M r P U B x) (hc : B ≤ C) : Paid M r P U C x := by
  refine ⟨hx.nonneg.trans hc,?_⟩
  intro φ hφ K hK he
  exact (hx.test φ hφ K hK he).trans (mul_le_mul_of_nonneg_left hc hK)

theorem Paid.move (hx : Paid M r P U B x) (h : ∀ g, P g → Q g)
    (hD : 0 ≤ D) (hv : ∀ g, P g → V g ≤ D * U g) :
    Paid M r Q V (D * B) x := by
  refine ⟨mul_nonneg hD hx.nonneg,?_⟩
  intro φ hφ K hK he
  rw [← mul_assoc]
  refine hx.test φ hφ _ (mul_nonneg hK hD) ?_
  intro g hg
  exact (he g (h g hg)).trans
    ((mul_le_mul_of_nonneg_left (hv g hg) hK).trans_eq (mul_assoc ..).symm)

theorem Paid.single (M : Model F) (r : ℝ) {g : Graph} (hg : P g) (hu : 0 ≤ U g) :
    Paid M r P U (U g) (Estimate.atom M r g) :=
  ⟨hu,fun _ _ _ _ he => he g hg⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Estimate
end
