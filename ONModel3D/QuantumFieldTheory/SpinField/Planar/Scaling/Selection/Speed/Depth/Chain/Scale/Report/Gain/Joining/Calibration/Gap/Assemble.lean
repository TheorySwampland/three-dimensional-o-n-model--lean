module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Collapse

/-! Choose a sweep for each active root. The choices are simultaneous
over the exterior tests. The correction can therefore be used in the
original probability kernel for every such test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap

open Finset Network Network.Flow
open Network.Flow.Slot (Mass)
open Letter.Period.Magnetic.Packing (Grid)
open Letter.Period.Magnetic.Report (Active Mode Step site site_mem)
open scoped Classical

variable {A Θ κ : Type} [Fintype A] [Fintype Θ] {F : Frame κ} {u Δ σ d L : ℝ}
    {m r : ℕ} {Ω : Type*}
    (S : Step F u Δ σ m A Θ) (U : A → Mass F u) (X : Exterior Ω A (Mass F u) m)

local notation "G" => Mass F u
local notation "Sites" => Active m S.r

def arrange (H : ∀ s j k, Finished S U X s j k r L d) : Bundle A G m r S.r where
  sweep s j i := if hi : i ∈ s.val then
    let k := s.val.equivFin ⟨i,hi⟩
    collapse (H s j k).pass (input S.mark (j k))
    else collapse (Pass.join 0) 0
  silent s j i hi := by rw [dite_eq_right hi]; rfl

theorem arrange_site (H : ∀ s j k, Finished S U X s j k r L d)
    (s : Sites) (j : Fin s.val.card → Mode A) (k : Fin s.val.card) :
    (arrange S U X H).sweep s j (site s.val k) =
      collapse (H s j k).pass (input S.mark (j k)) := by
  simp only [arrange,dite_eq_left (site_mem s.val k)]
  have he : s.val.equivFin ⟨site s.val k,site_mem s.val k⟩ = k :=
    s.val.equivFin.apply_symm_apply k
  rw [he]

theorem assemble [Nonempty A] (h : ∀ s j k, Nonempty (Finished S U X s j k r L d)) :
    ∃ b : Bundle A G m r S.r, Decay S b U L d ∧
      ∀ ω i, b.Represents S.mark i (X.source ω i) (X.base ω) (X.variation ω i) (X.test ω) := by
  let H := fun s j k => (h s j k).some
  let b := arrange S U X H
  refine ⟨b,?_,fun ω i s j => ?_⟩
  · intro s j k v
    unfold b
    rw [arrange_site S U X H,collapse_output]
    exact (H s j k).price _
  by_cases hi : i ∈ s.val
  · obtain ⟨k,rfl⟩ : ∃ k, site s.val k = i :=
      ⟨s.val.equivFin ⟨i,hi⟩,congrArg Subtype.val (s.val.equivFin.symm_apply_apply ⟨i,hi⟩)⟩
    simp only [b,arrange_site,collapse_edit,collapse_output]
    exact (H s j k).observe ω
  rw [inactive i _ (X.centered ω i) _ _ hi,b.silent_output s j hi,_root_.zero_apply,map_zero]
  simp only [b.silent_edit s j hi,_root_.zero_apply,mul_zero,sum_const_zero,zero_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap
end
