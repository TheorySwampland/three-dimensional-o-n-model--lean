module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Display.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Terminal.Majorant

/-! Reindex the original stopping labels by their common assignment and preserve the complete joint magnetic reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Display

open Finset Network Network.Flow Acceleration Calibration
open Letter.Period.Magnetic
open Initial (Tested)
open Initial.Place (act compose)
open Letter.Period.Magnetic.Recovery (reprice reprice_point reprice_tested)
open Letter.Period.Magnetic.Recovery.Seed (act_compose)
open Report (tile tile_zero)
open Function (update update_self update_of_ne update_eq_self)
open Support (Space Fiber)
open Slot (Mass Local)
open Mark.Tree (nodes)
open Critical (Spacing)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Circuit.Action (Port moved)
open Exterior (Reading)
open scoped Classical

variable {κ ι α : Type} {F : Frame κ} {u v r H δ : ℝ} {m n : ℕ} {B : Finset Site}
    (g : Cluster.Scheme F u r H δ m n) {η θ : Wide}
    {D : ι → Route} {G : Finset ι}
local notation "v₀" => r*(1/2+δ)
set_option maxHeartbeats 1200000
variable [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (π : α ↪ ι) {x : α → Site} (hx : ∀ i, (D (π i)).kind = .letter (x i))
    (hw : η.val ≤ θ.val) (z : Sample F u (r*(1/2+δ)) r D)
    {a : Input F u (r*(1/2+δ)) r D → Space F (r*(1/2+δ)) r B}
    {Q : Space F (r*(1/2+δ)) r B →L[ℝ] ℝ}
local notation "W₀" => reprice (F := F) (le_refl u) hw
variable [Fintype α] (hG : G = univ.image π)
    {o : F.Tables} {O : Family}
variable {Ω C : Type} [Fintype Ω] [Fintype C]
    (ξ : Ω → Input F u (r*(1/2+δ)) r D)
    (e : Ω ≃ (α → C)) (Y : C → Mass F u) (k : Ω → ℝ)
    (hξ : ∀ j i, HEq (ξ j (π i)) (reprice (le_refl u) hw (Y (e j i))))

omit [DecidableEq α] [Fintype Ω] [Fintype C] in
include hG hξ in
theorem matched (j : Ω) :
    put Gᶜ (insertions η z) (ξ j) = blend π hx hw z (Y ∘ e j) := by
  funext i
  by_cases hi : ∃ l, π l = i
  · obtain ⟨l,rfl⟩ := hi
    have hm : π l ∈ G := hG ▸ mem_image_of_mem _ (mem_univ l)
    have he : ξ j (π l) = localMass (hx l) (v₀) r (W₀ (Y (e j l))) :=
      eq_of_heq ((hξ j l).trans (local_heq (hx l) (v₀) r _).symm)
    rw [blend,adjoin_at,put,Action.reset,compl_compl,ite_eq_left hm,he]
    rfl
  have hn : i ∉ G := by simpa only [hG,mem_image,mem_univ,true_and] using hi
  rw [blend,adjoin_off _ _ _ i hi,put,Action.reset,compl_compl,ite_eq_right hn]

include hG hξ in
theorem joint (Q : Space F (v₀) r B →L[ℝ] ℝ)
    (a : Input F u (v₀) r D → Space F (v₀) r B) :
    (∑ j, k j * Q (a (put Gᶜ (insertions η z) (ξ j)))) =
      ∑ y : α → C, k (e.symm y) * reader π hx hw z Q a (Y ∘ y) := by
  refine Fintype.sum_equiv e _ _ fun j => ?_
  rw [e.symm_apply_apply,reader,matched π hx hw z hG ξ e Y hξ j]

include hG hξ in
theorem criterion {c : ℝ} (Q : Space F (v₀) r B →L[ℝ] ℝ)
    (a : Input F u (v₀) r D → Space F (v₀) r B) :
    Terminal.Majorant η D G ξ k Q a c ↔
      ∀ z : Sample F u (v₀) r D,
        |∑ y : α → C, k (e.symm y) * reader π hx hw z Q a (Y ∘ y)| ≤
          c * ∏ i ∈ Gᶜ, Prune.charge η (D i) (z i) := by
  unfold Terminal.Majorant
  exact forall_congr' fun z => by rw [joint π hx hw z hG ξ e Y k hξ Q a]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Display
end
