module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Matrix

/-! The ordinary records at the origin certify all inverse identities needed by the directional derivative of a retained graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph

open Filter Finset Real WordJet PowerSeries
open Network Network.Diagram
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready Suitable Margin)
open Contact (Words Initial Controlled Valid Realization fill wall form code)
open scoped Classical Topology

variable {κ α β : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ}
    {b : Book κ} {t : F.Tone}
    {L j k s : ℕ} {H K M ε δ c K' : ℝ}
    {r : Realization b t} {f g : Words t → Direction}
open Arm (Graded)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {p : ℕ → ℕ → List Signal.Mark → X → Direction} {x y : X}

theorem tangent_finish (P : Cut.Program α β) (u : Cut.Slot α β → X → Direction)
    (v : Cut.Slot α β → Direction) (hu : ∀ z, Graded (u z))
    (hv : ∀ i, ∀ z ∈ P.factors i, tangent (u z) x y = v z) :
    tangent (fun z => P.finish C (fun a => u a z)) x y = terms P (fun a => u a x) v := by
  have hg (i : P.I) (j) (_ : j ∈ univ) := hu (P.item i j)
  have hm (i : P.I) (_ : i ∈ univ) :=
    (Graded.constant (P.weight i)).mul (Graded.prod (hg i))
  simp only [Cut.Program.finish_eq_sum]
  rw [tangent_sum hm]
  refine sum_congr rfl fun i _ => ?_
  rw [tangent_mul (Graded.constant _) (Graded.prod (hg i)),tangent_const,
    zero_mul,zero_add,tangent_prod (hg i)]
  refine congrArg (_ * ·) (sum_congr rfl fun j _ => ?_)
  rw [hv i _ (P.item_mem i j)]
  have he : @Finset.erase _ (fun a b => Classical.propDecidable (a = b)) univ j =
      univ.erase j := by
    ext a
    simp only [mem_erase]
  rw [he]

local notation "p₁" => Contact.probe b p
local notation "G" => Short.read b.unit b.base b.left b.right p

set_option maxHeartbeats 1200000 in
theorem tangent_read (hp : ∀ s j w, Graded (p s j w))
    (hw : (b.scheme (form t)).Bounded L H) (hK : 1 ≤ K)
    (hd : 0 ≤ δ) (hfee : δ*Cut.Wall.feeAt κ L H K ≤ 1)
    (hi : Initial b t ε j r (p₁ s j t 0) K δ)
    (hv : Valid b t ε j) (x y : X) :
    tangent (G s j t) x y = differential b t (p₁ s j t x)
      (fun u => tangent (Short.ordinary b.unit p s j t u) x y) := by
  rw [differential_apply,← Contact.fill_eq]
  refine tangent_finish (code b t)
    (fun z v => Short.slot b.unit b.base b.left b.right p s j t v z) _
    (Short.graded_slot b.unit b.base b.left b.right hp s j t) ?_
  intro i z hz
  rcases z with u | ⟨a,l,d,e⟩
  · rfl
  obtain ⟨hl,he⟩ := hv i _ hz
  have hs := (hi.stable hw hK hd hfee hl he).1
  exact gate_tangent (p := Short.ordinary b.unit p s j t) (fun _ => hp _ _ _) hs x y d e

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph
end
