module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Stem
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Inputs
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Priced

/-! Recover the zeroth coefficient of each normalizing pair from the original reference probability, together with the full word price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Response

open Critical Filter Finset Real WordJet TreeJet Reference
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Network
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready)
open scoped Classical Topology

variable {κ A X : Type} [Fintype κ] [DecidableEq κ] [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Flow.Frame κ} {b : Book κ} {l : Filter ℕ} {P : ℕ → ℝ} {N : ℕ → ℕ}
    {m : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A}
    {mark : Fin 2 → A → ℝ} {Y : ℕ → Signal.Mark → ℕ × Finset Site}
    {q : ℕ → ℤ → Letters A} {U : ℤ → Reference.Expansion ℕ A X}
    {M : ℕ → F.Tone → ℝ} {C B L c α ε : ℝ}

set_option maxHeartbeats 1800000 in
theorem register (h : Exchange.Inputs l N K β q U)
    (hex : Contact.Expenses K Y mark q U l F b P N α C)
    (hend : Contact.Endpoints K Y mark q l F b P N M α C B L c)
    (hB : 1 ≤ B) (hL : 0 ≤ L) (k : ℕ) (he : 0 < ε) :
    ∃ D ≥ (1:ℝ), ∀ᶠ s in l, ∀ t, F.size t ≤ P s →
      ∀ j ∈ Icc (Meet.Weight.start C (F.size t)) (N s),
      ∀ x, ‖x‖ ≤ 1 → ∀ u, Ready α t j u →
      let p := Contact.marks b t j u
      let T := Survey.panel K (Y j) mark p
      let g := Profile.test U s (-(j:ℤ)) (S := T.sites)
      testNorm k 1 (T.series g x) ≤ D*exp (ε*j)*(Survey.allowance B L)^(p.length+1) ∧
        ∀ i : Survey.Index p,
          0 < Profile.base (Profile.test U s (-(j:ℤ)) (pairTest mark (p.get i).2.1)) := by
  obtain ⟨D,hD,hd⟩ := hex.control hend hB hL h.base k ε he
  refine ⟨D,hD,?_⟩
  filter_upwards [hd,hend] with s hd ht t hsize j hj x hx u hu p T g
  constructor
  · have hlen : p.length = u.card := Contact.marks_length u
    rw [hlen]
    exact hd t hsize j hj x hx u hu
  obtain ⟨_,_,hrest⟩ := ht t hsize
  intro i
  rw [reference_read p mark K (Y j) (h.consistent s (-(j:ℤ))) i]
  exact ((hrest j hj u hu).1.pair i).trans_eq
    (congrFun (h.base s (-(j:ℤ)) T.sites) (T.pair i)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Response
end
