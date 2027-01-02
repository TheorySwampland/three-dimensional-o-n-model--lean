module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Charges
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Assess

/-! All free coordinates, old and new, can be supplied by a single external test without changing the paid factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune

open Finset
open Roster (Words)
open scoped Classical

variable {ι C : Type} {X T R : Finset Site} (h : Division X T R)
    (E : Finset (Finset Site))
set_option maxHeartbeats 700000
variable [Fintype ι] [DecidableEq ι] (G : Finset ι)
open Network Network.Flow Acceleration
open Slot (Mass)
open Support (Space)
open Cluster (site)
variable {κ : Type} {F : Frame κ} {u v r H : ℝ} {D : ι → Route} {E : Finset (Finset Site)}
    (he : Register.Packet H E) (x x' : Input F u v r D)
    (a a' : ∀ i, Space F v r (site he i))
    (c c' : Words (Mass F u) T) (e e' : Words (Mass F u) R)

theorem Division.put_load :
    put (h.charged E G) (load he x a (h.merge c e)) (load he x' a' (h.merge c' e')) =
      load he (put Gᶜ x x') a (h.merge c e') := by
  funext i
  rcases i with i|i|i
  · by_cases hi : i ∈ G <;> (simp [put,Action.reset,load,h.charged_old,hi]; rfl)
  · simp [put,Action.reset,load,h.charged_group]; rfl
  have hm : i.val ∈ T ∪ R := h.union ▸ i.property
  rcases mem_union.mp hm with ht | hr
  · have hc (b : Words (Mass F u) R) : h.merge c b i = c ⟨i.val,ht⟩ :=
      h.merge_left c b ⟨i.val,ht⟩
    simp [put,Action.reset,load,h.charged_letter,ht,hc]; rfl
  have hn : i.val ∉ T := fun hi => disjoint_left.mp h.apart hi hr
  have hc (b : Words (Mass F u) T) : h.merge b e' i = e' ⟨i.val,hr⟩ :=
    h.merge_right b e' ⟨i.val,hr⟩
  simp [put,Action.reset,load,h.charged_letter,hn,hc]; rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
