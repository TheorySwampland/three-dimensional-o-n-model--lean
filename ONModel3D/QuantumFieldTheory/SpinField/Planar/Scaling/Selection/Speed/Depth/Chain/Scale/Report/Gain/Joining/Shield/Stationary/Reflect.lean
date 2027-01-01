module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Natural

/-! A descendant retained above the projection level has an original
node name. Thus a paid descendant at a stopping layer can be moved
back to the short chart, including its price ancestry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Physical.Window

variable {m j k n : ℕ} {L R : Experiment.Layout m} {Λ Z : Finset Site}
    {x : R.Index} (h : Experiment.Extends (region L Λ) R n)

theorem level_send (v : L.Index) :
    R.level (send h v) = n+1+L.level v := by
  rcases v with ⟨z,d⟩|z
  · rfl
  exact Nat.add_assoc _ _ _

theorem reflect_below {v : L.Index} (hx : x ∈ below R (send h v))
    (he : n+2 ≤ R.level x) :
    ∃ y ∈ below L v, send h y = x := by
  have hd : Descends R (send h v) x := (mem_filter.mp hx).2
  clear hx
  induction hd with
  | first => exact ⟨v,below_self ..,rfl⟩
  | @step i d _ ih =>
    have hh := daughter_level (L := R) i d
    obtain ⟨y,hy,hz⟩ := ih (by omega)
    have hu := level_send h y
    rw [hz] at hu
    rcases y with y|y
    · change _ = n+1+0 at hu
      omega
    refine ⟨daughter L y d,below_closed L v y hy d,?_⟩
    rw [digit,show h.embed y = i from Sum.inr.inj hz]

def touching (hz : ∀ z ∈ Z, (j+1,z) ∈ L.nodes) (A : Finset L.Index) :=
  univ.filter fun z => ∃ x ∈ A, x ∈ (shadows hz).sites z

theorem touch_iff (hz : ∀ z ∈ Z, (j+1,z) ∈ L.nodes) (A : Finset L.Index) (z : ↥Z) :
    z ∈ touching hz A ↔ ∃ x ∈ A, x ∈ (shadows hz).sites z := by simp [touching]

theorem reflect_price (he : n+1+j = k)
    (hz : ∀ z ∈ Z, (j+1,z) ∈ L.nodes) (hz' : ∀ z ∈ Z, (k+1,z) ∈ R.nodes)
    {S : Finset R.Index} {z : ↥Z} (hx : x ∈ S)
    (hy : x ∈ (shadows hz').sites z) (ha : n+2 ≤ R.level x) :
    z ∈ touching hz (chosen (L := region L Λ) h S) := by
  have hr : send h (root hz z) = root hz' z :=
    congrArg Sum.inr (Subtype.ext (Prod.ext (by change n+1+(j+1) = k+1; omega) rfl))
  obtain ⟨y,h₁,h₂⟩ := reflect_below h (v := root hz z) (by rw [hr]; exact hy) ha
  refine (touch_iff _ _ _).mpr ⟨y,?_,h₁⟩
  have hu := level_send h y
  rw [h₂] at hu
  rcases y with y|y
  · change _ = n+1+0 at hu
    omega
  exact (mem_chosen h S).mpr (by change place h y = x at h₂; rwa [h₂])

end Physical.Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
