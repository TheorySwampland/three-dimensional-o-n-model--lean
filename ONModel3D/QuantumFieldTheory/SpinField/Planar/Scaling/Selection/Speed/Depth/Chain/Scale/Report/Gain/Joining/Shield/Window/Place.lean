module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Depth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Word

/-! Compare two restart depths through the upper part of the same
tree. Above the chosen cut, site names and all digits are unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Physical.Window

variable {m n j k : ℕ} {L R : Experiment.Layout m}

theorem combine (L : Experiment.Layout m) (a b : ℕ) :
    (L.grow a).grow b = L.grow (a+b) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Experiment.Layout.grow,ih,Nat.add_succ]; rfl

theorem nodes (L : Experiment.Layout m) (hk : n+1+j = k) (i : ℕ) (z : Site) :
    (n+1+i,z) ∈ (L.grow (k+1)).nodes ↔ (i,z) ∈ (L.grow (j+1)).nodes := by
  rw [show k+1 = j+1+(n+1) by omega,← combine L (j+1) (n+1)]
  exact Experiment.Layout.node_iff _ _ _ _

theorem steps (L : Experiment.Layout m) (hk : n+1+j = k) :
    Experiment.Extends (L.grow (j+1)) (L.grow (k+1)) n := by
  rw [show k+1 = j+1+(n+1) by omega,← combine L (j+1) (n+1)]
  exact Experiment.Layout.embedding _ _

def place (h : Experiment.Extends L R n) (z : ↥L.nodes) : R.Index := .inr (h.embed z)

theorem place_injective (h : Experiment.Extends L R n) : Function.Injective (place h) :=
  fun _ _ e => h.injective (Sum.inr.inj e)

def select (h : Experiment.Extends L R n) (A : Finset R.Index) : Finset ↥L.nodes :=
  univ.filter fun i => place h i ∈ A

theorem selected {A : Finset (L.grow (k+1)).Index} (hk : n+1+j = k)
    (ha : ∀ x ∈ A, n+2 ≤ (L.grow (k+1)).level x) :
    (select (steps L hk) A).image (place (steps L hk)) = A := by
  ext x
  constructor
  · intro hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hv).2
  intro hx
  have hm := ha x hx
  have he : ∃ i, place (steps L hk) i = x := by
    rcases x with x|⟨⟨l,z⟩,hz⟩
    · change n+2 ≤ 0 at hm
      omega
    change n+2 ≤ l+1 at hm
    have hl : n+1+(l-(n+1)) = l := by omega
    have ht : (l-(n+1),z) ∈ (L.grow (j+1)).nodes :=
      (nodes L hk _ _).mp (by rwa [hl])
    exact ⟨⟨_,ht⟩,congrArg Sum.inr (Subtype.ext (Prod.ext hl rfl))⟩
  obtain ⟨i,rfl⟩ := he
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩

end Physical.Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
