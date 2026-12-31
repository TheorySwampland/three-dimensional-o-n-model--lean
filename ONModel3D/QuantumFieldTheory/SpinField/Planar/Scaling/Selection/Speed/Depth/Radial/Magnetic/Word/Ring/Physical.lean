module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring.Tree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring.Switch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Separation.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Realize

/-! The annular exchange bound on the actual limiting letter law.
The same constants apply to every depth of its true reporting tree,
with all exterior input blocks retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring

open MeasureTheory NonGaussian StatisticalMechanics
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band (observed)
open Recovery.Layer.Band.Tree (word power combine extent pair)
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Meet.Separation (remote measurable_remote)
open WordJet.Shield (mix)
open scoped Classical

def remove {A : Type} [Fintype A] {r : ℕ} (b : Law A) (m : ℕ)
    (K : Site → Word A r → Law A) (i : Site) :=
  if i ∈ box m then (fun _ => b) else K i

theorem physical {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 < C ∧ 0 < c ∧
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
      {j : ℕ} {K : Reference.Channel (width j) A} (hi : Meet.Mixing.Interior K)
      (q : Reference.Letters A) {η : ℝ}, η ≤ δ → Meet.Restart.Tagged.Visits ν η hi q →
    ∀ (t m n N : ℕ), 17 ≤ n → m ≤ n → n ≤ N → ∀ b : Law A,
      let r := extent j t
      let P := remove b m (power (Meet.Terminal.rule hi) t)
      let μ := observed (pair P q.toMeasure)
        (word (combine m r) Prod.fst) (remote r n N) (word n Prod.snd)
      mix Finset.univ (fun x => μ.real {x}) Prod.fst swap
        (4*(2*(C*(1+(n:ℝ))^2 * Real.exp (-(c*((n:ℝ)-m)))))) := by
  obtain ⟨δ,C,c,hδ,hC,hc,h⟩ := separated hν ht
  refine ⟨δ,C,c,hδ,hC,hc,?_⟩
  intro A _ _ _ _ j K hi q η hη hv t m n N hn hm hN b r P μ
  exact exchange_bound (pair P q.toMeasure)
    (Recovery.Layer.Band.Tree.word_measurable (combine m r) measurable_fst)
    (measurable_remote r n N) (Recovery.Layer.Band.Tree.word_measurable n measurable_snd)
    (h (P := P) le_rfl hm hN (Meet.Separation.relax (hv t n hn) hη)
      (fun i hi => (ite_eq_right hi).symm))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring
end
