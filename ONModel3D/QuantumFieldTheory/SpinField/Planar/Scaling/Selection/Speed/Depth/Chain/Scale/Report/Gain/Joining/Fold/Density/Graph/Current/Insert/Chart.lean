module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Drive

/-! Use a common logarithmic cost for an insertion point, the length of its arm, and the signed reference time. The parameter space can have continuously varying centers and radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Insert

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move
open Network.Flow (Frame Wide Hulled)
open WordJet (Direction)
open PowerSeries (coeff)
open Real (exp log)
open scoped Topology Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5100

variable {κ X P Q : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace P] [MeasurableSpace Q] {F : Frame κ}
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X}
    {q : Family ℕ X (Table.Map F.Tone)} {d : P → ℝ}
    {K H : Table.Map F.Tone → P → ℝ} {T U : ℕ → ℕ → X → P → Direction}

def Chart (l : Filter ℕ) (w : ℕ → ℝ) (v : Family ℕ X X) (q : Family ℕ X (Table.Map F.Tone))
    (d : P → ℝ) (K : Table.Map F.Tone → P → ℝ) (T : ℕ → ℕ → X → P → Direction) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (A Z : Family ℕ X (Table.Map P)) (W : Table.Map F.Tone → Table.Map P),
    BoundedCoeff l A ∧ Evaluates l w q W Z ∧ Modulo l w v A Z ∧
    (∀ z p, W z p = exp (-(ε * d p)) * K z p) ∧
    ∀ B : ℝ, ∀ᶠ s in l, ∀ n i, i ≤ n → ∀ x p, d p ≤ B*window w s →
      A s i (fun _ => x) p = exp (-(ε * d p)) * coeff i (T s n x p)

theorem Chart.add (h : Chart l w v q d K T) (h' : Chart l w v q d H U) :
    Chart l w v q d (fun z p => K z p + H z p) (fun s n x p => T s n x p + U s n x p) := by
  intro ε hε
  obtain ⟨A,Z,W,hA,hZ,hm,he,hr⟩ := h ε hε
  obtain ⟨B,Y,V,hB,hY,hn,hf,hs⟩ := h' ε hε
  refine ⟨_,_,_,bounded_add hA hB,hZ.add hY,hm.add hn,?_,fun C => ?_⟩
  · intro z p
    change W z p + V z p = _
    rw [he,hf,mul_add]
  filter_upwards [hr C,hs C] with s h₁ h₂ n i hi x p hp
  change A s i (fun _ => x) p + B s i (fun _ => x) p = _
  rw [map_add (coeff i),mul_add]
  exact congrArg₂ (· + ·) (h₁ n i hi x p hp) (h₂ n i hi x p hp)

theorem Chart.zero (l : Filter ℕ) (w : ℕ → ℝ) (v : Family ℕ X X)
    (q : Family ℕ X (Table.Map F.Tone)) (d : P → ℝ) :
    Chart l w v q d (fun _ _ => 0) (fun _ _ _ _ => 0) := by
  intro ε _
  have hA : BoundedCoeff l (0 : Family ℕ X (Table.Map P)) := fun _ =>
    IsBigO.of_bound 0 (.of_forall fun _ => by simp)
  refine ⟨0,0,fun _ => 0,hA,⟨hA,?_⟩,Modulo.refl _ _,?_,fun B => ?_⟩
  · intro y _
    refine Agree.eq fun m => .of_forall fun z => ?_
    simp only [values,jet_eq_sum,term,Function.comp_apply,Pi.zero_apply,
      FormalMultilinearSeries.zero_apply,_root_.zero_apply,sum_const_zero]
  · exact fun _ _ => (mul_zero _).symm
  exact .of_forall fun s n i _ x p _ => by rw [map_zero,mul_zero]; rfl

theorem Chart.sum {ι : Type} (D : Finset ι)
    (A : ι → Table.Map F.Tone → P → ℝ) (S : ι → ℕ → ℕ → X → P → Direction)
    (h : ∀ i ∈ D, Chart l w v q d (A i) (S i)) :
    Chart l w v q d (fun z p => ∑ i ∈ D, A i z p)
      (fun s n x p => ∑ i ∈ D, S i s n x p) := by
  induction D using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact Chart.zero l w v q d
  | @insert i D hi ih =>
    simp only [sum_insert hi]
    exact Chart.add (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Insert
end
