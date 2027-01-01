module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Atoms
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Scope

/-! On tests supported by the visited set, all initial terms using a site outside the set vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Route.Trace

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Activation.Record (atoms Equivalent direction termPrice)
open Translation (Tilt)

variable {W : Type} [MeasurableSpace W] {A : Type} [MeasurableSpace A] [Fintype A]
    {Z : Tilt A} {f : (↥Z.zone → A) → ℝ}
    {ξ : Finset Site → (↥Z.zone → A) → N W} {X Y : Finset Site}
    {whereAt : W → Finset Site} {t K δ : ℝ}

theorem restrict_atoms
    (hξ : ∀ S ⊆ X, ∀ x, ∀ g : Table.Map W, (∀ w, whereAt w = S → g w = 0) →
      N.eval _ (ξ S x) g = 0) (l : ℕ) :
    Equivalent whereAt Y id measurable_id (atoms Z f X ξ t l) (atoms Z f (X ∩ Y) ξ t l) := by
  intro g hg
  have he : N.pre id measurable_id g = g := Table.ext fun _ => by rw [N.pre_apply,id_eq]
  rw [he]
  simp only [atoms,map_sum,_root_.sum_apply,map_smul,_root_.smul_apply]
  symm
  refine sum_subset ?_ ?_
  · intro S hS
    obtain ⟨hs,hn⟩ := mem_powersetCard.mp hS
    exact mem_powersetCard.mpr ⟨hs.trans inter_subset_left,hn⟩
  intro S hS hn
  obtain ⟨hs,hl⟩ := mem_powersetCard.mp hS
  refine sum_eq_zero fun x _ => ?_
  rw [hξ S hs x g (fun w hw => hg w fun h => hn
    (mem_powersetCard.mpr ⟨subset_inter hs (hw ▸ h),hl⟩)),smul_zero]

end Activation.Route.Trace

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
