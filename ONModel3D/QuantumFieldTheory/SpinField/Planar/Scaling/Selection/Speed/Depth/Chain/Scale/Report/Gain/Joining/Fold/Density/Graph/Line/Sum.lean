module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Evaluation

/-! A finite sum of columns uses a single admissible window and a single drift multiplier, including the empty family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Line

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move
open Network.Flow (Frame Wide)
open WordJet (Direction)
open PowerSeries (coeff)
open scoped Topology Classical

variable {κ X P Q : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace P] [MeasurableSpace Q]
    {F : Frame κ} {l : Filter ℕ} {w : ℕ → ℝ}
    {v : Family ℕ X X} {q : Family ℕ X (Table.Map F.Tone)}
    {ρ σ : ℝ}

variable {K H : Table.Map F.Tone → Table.Map (P × ℕ)}
    {T U : Trace X P}

theorem Record.add (h : Record l w v q K T) (h' : Record l w v q H U) :
    Record l w v q (fun z => K z + H z)
      (fun s n x a p j => T s n x a p j + U s n x a p j) := by
  intro ρ σ hρ hσ
  obtain ⟨A,B,hA,hB,hm,hr⟩ := h hρ hσ
  obtain ⟨D,E,hD,hE,hn,hs⟩ := h' hρ hσ
  refine ⟨_,_,bounded_add hA hD,writes (hB.add hE) (fun z => (map_add _ _ _).symm),
    hm.add hn,?_⟩
  intro C
  filter_upwards [hr C,hs C] with s h₁ h₂ n i hi x a p j ha hj
  change A s i (fun _ => x) (a,p,j) + D s i (fun _ => x) (a,p,j) = _
  rw [map_add (coeff i),mul_add]
  exact congrArg₂ (· + ·) (h₁ n i hi x a p j ha hj) (h₂ n i hi x a p j ha hj)

theorem Record.zero (v : Family ℕ X X) (w : ℕ → ℝ)
    (q : Family ℕ X (Table.Map F.Tone)) (l : Filter ℕ) :
    Record (P := P) l w v q (fun _ => 0) (fun _ _ _ _ _ _ => 0) := by
  intro ρ σ hρ hσ
  have hA : BoundedCoeff l (0 : Family ℕ X (Table.Map (Index P))) := by
    intro n
    exact Asymptotics.IsBigO.of_bound 0 (.of_forall fun s => by simp)
  refine ⟨0,0,hA,⟨hA,?_⟩,Modulo.refl _ _,?_⟩
  · intro y _
    refine Agree.eq fun m => .of_forall fun z => ?_
    simp only [values,jet_eq_sum,term,Function.comp_apply,Pi.zero_apply,
      FormalMultilinearSeries.zero_apply,_root_.zero_apply,sum_const_zero,map_zero]
  intro C
  refine .of_forall fun s n i _ x a p j _ _ => ?_
  rw [map_zero,mul_zero]
  rfl

theorem Record.sum {ι : Type} (D : Finset ι)
    (A : ι → Table.Map F.Tone → Table.Map (P × ℕ)) (S : ι → Trace X P)
    (h : ∀ i ∈ D, Record l w v q (A i) (S i)) :
    Record l w v q (fun z => ∑ i ∈ D, A i z)
      (fun s n x a p j => ∑ i ∈ D, S i s n x a p j) := by
  induction D using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact Record.zero v w q l
  | @insert i D hi ih =>
    simp only [sum_insert hi]
    exact Record.add (h i (mem_insert_self _ _))
      (ih fun j hj => h j (mem_insert_of_mem hj))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Line
end
