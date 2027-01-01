module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Stationary.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Live

/-! Only the central private cells are read by an upper stop. Below
the prices, every erased factor belongs to this same central cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Physical.Stationary

open Physical.Window (region send send_below send_member chosen)
open Shield.Lattice (Space Scene Query)
open Layer (Issue)
open TreeLaw (live first live_iff)

variable {m ℓ n d N k r₀ R v i : ℕ} {Λ : Finset Site}
    {o : Space} {L : Experiment.Layout m}

variable {σ : Layer.Sensor ((region L Λ).grow (k+1))} (g : Scene ((region L Λ).grow (k+1)) ℓ N v R o σ) (mask : Issue ((region L Λ).grow (k+1)) n → Prop)
    {I : Finset (Query ((region L Λ).grow (k+1)) n ℓ N v R o)}
    {M : Layout (Query ((region L Λ).grow (k+1)) n ℓ N v R o)}
    {hr : r₀ ≤ R} {ho : g.Order mask M}
    {E : Epoch ((region L Λ).grow (k+1)) (g.dossier d mask) M N k d}
    {ha : (I : Set (Query ((region L Λ).grow (k+1)) n ℓ N v R o)).Pairwise M.apart}

local notation "F₀" => Frames.slice (frames (Scene.room g d ho hr) E) I ha

def Interior (A : Finset L.Index) (s : ℕ) :=
  ∀ z : ↥L.leaf, TreeLaw.first L z ∈ live A → z.val ∈ box s

theorem inside (hn : N ≤ k+2+i) :
    Interior (L := L) (chosen (L := region L Λ) ((region L Λ).embedding k) (F₀).bottom)
      (core m i v R o) := by
  intro z hz
  obtain ⟨x,hx,hy⟩ := (live_iff _ _).mp hz
  let h := (region L Λ).embedding k
  have hm := send_member (L := L) (Λ := Λ) h hx
  have hr := send_below (L := L) (Λ := Λ) h hy
  obtain ⟨u,_,hh⟩ := mem_biUnion.mp hm
  have ht := below_subset (g.dossier d mask u).closed (mem_filter.mp hh).1 hr
  exact within g mask (u := u) (y := send (L := L) (Λ := Λ) h (.inr (TreeLaw.first L z)))
    (d := d) hn ht (below_self ..)

end Physical.Stationary

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
