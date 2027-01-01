module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Layout

/-! Transfer a permutation through a product with arbitrary normal
inputs, by testing its slots separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube

open Network Network.Flow Function
open Recovery.Letter.Restart.Symmetry (Group3)
open Slot (Mass Room)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Recovery.Seed (separate_eq)
open Placement (Layout)
open Initial (Separate product_tested)

variable {κ : Type} {F : Frame κ} {u γ : ℝ} {η : Wide} {k : ℕ}
    {L : Layout F u u k} {g : Group3} {e : Equiv.Perm (Fin k)}

theorem Matches.product (hm : Matches L g e) (h : Room F u η γ)
    {T : Mass F u →L[ℝ] ℝ} (ht : Initial.Tested T) (hp : Gap.Fan.Permutes η T)
    (Y : Fin k → Mass F u) :
    T (action g (L.product η h.fit.one h.upper Y)) =
      T (L.product η h.fit.one h.upper (fun i => action g (Y (e i)))) := by
  obtain ⟨t,ht⟩ := ht
  let f (X : Fin k → Mass F u) := T (action g (L.product η h.fit.one h.upper X))
  let z (X : Fin k → Mass F u) := T (L.product η h.fit.one h.upper (fun i => action g (X (e i))))
  have hf : Separate f := by
    intro X i
    simp only [f,ht,action,eval_push]
    exact product_tested _ _ _ _ X i _
  have hz : Separate z := by
    intro X i
    obtain ⟨j,rfl⟩ := e.surjective i
    let W := fun l => action g (X (e l))
    have he (v : Mass F u) : (fun l => action g (update X (e j) v (e l))) =
        update W j (action g v) := by
      funext l
      by_cases hl : l = j <;> simp [W,hl]
    simp only [z,he,ht]
    exact tested_push g⁻¹ (product_tested L η h.fit.one h.upper W j t)
  exact separate_eq η hf hz (hm.atom h hp) Y

theorem Matches.same (hm : Matches L g e) {h : Room F u η γ} {o : F.Tables}
    (hi : Initial.Place.Invariant F (Flow.value F.cost F.period_pos o η.width))
    (Y : Fin k → Mass F u) :
    Same h o (action g (L.product η h.fit.one h.upper Y))
      (L.product η h.fit.one h.upper (fun i => action g (Y (e i)))) := by
  intro O hO
  exact hm.product h ⟨_,fun _ => rfl⟩ (permutes h o hO hi) Y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube
end
