module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Price

/-! The exact past includes all prescribed exterior observations.
Within the local window it presents precisely the restricted
history, giving a test of the annular estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw

open Finset Filter Reference
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Trial (Joint)
open scoped Classical

variable {Ω Θ U V C E : Type} {s m R R' p l L L' n : ℕ}
    {W : Tape Ω Θ U V C E s m R} {t : Θ}
variable {r : Sequence s R n}

namespace Sequence

theorem Compatible.test (h : r.Compatible W p l t) (j : Fin n) :
    let e := r.task j
    let P := r.process W p l t
    (W.ports p t e).Test (Trace.window 0 e.2.val) (Trace.window l e.2.val)
      (P.full j) (P.mark j) Prod.snd := by
  intro e P
  refine ⟨?_,?_,?_,?_⟩
  · exact fun x z he => congrArg (W.grade e.1)
      ((he _ (Trace.window_self 0 e.2.val)).1 e.2.property)
  · intro x z he i hi hi'
    change W.key p l t e x = W.key p l t e z at he
    exact Tape.key_eq.mp he ⟨i,hi'⟩ (mem_sdiff.mp hi).1
  · intro x z hi hv
    refine Tape.key_eq.mpr fun k hk => ?_
    by_cases h₁ : k.val ∈ Trace.window 0 e.2.val
    · exact Tape.known_of_cell ((hi _ h₁).1 k.property)
    exact hv _ (mem_sdiff.mpr ⟨hk,h₁⟩) k.property
  intro x z he hv
  change W.key p l t e x = W.key p l t e z at he
  refine Prod.ext (r.key_eq.mpr ⟨?_,?_,?_⟩) he
  · funext k
    by_cases hk : k.val ∈ Trace.window l e.2.val
    · exact (Tape.key_eq.mp he k hk).1
    exact congrArg W.letter ((hv _ hk).1 k.property)
  · obtain ⟨i,hi⟩ := Infinite.exists_notMem_finset (Trace.window l e.2.val ∪ box (8*R))
    exact (hv i (fun hh => hi (mem_union_left _ hh))).2 (fun hh => hi (mem_union_right _ hh))
  rintro ⟨a,k⟩ ha
  by_cases hk : k.val ∈ Trace.window l e.2.val
  · exact (Tape.known_iff.mp (Tape.key_eq.mp he k hk)).2 a ((h j (a,k) hk).mp ha)
  exact congrArg (W.grade a) ((hv _ hk).1 k.property)

open Real (exp)

theorem Compatible.toll [Fintype Ω] [Fintype Θ] [Fintype C] {J : Joint Ω Θ U V R' R} {d D : ℝ}
    (h : r.Compatible W p l t) (hg : W.Guarded J p l d D)
    (j : Fin n) (hj : (r.task j).2.val ∈ box (3*R)) :
    (r.process W p l t).toll J.Q j ≤ D*(1+(l:ℝ))^3*exp (-(d*l)) :=
  hg t (r.task j) hj _ _ _ (h.test j)

end Sequence

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw
end
