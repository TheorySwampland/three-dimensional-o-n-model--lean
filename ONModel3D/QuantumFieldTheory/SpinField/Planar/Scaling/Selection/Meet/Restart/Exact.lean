module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Adjoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Iteration

/-! Finite restart on the original lattice. The hidden angular
sample is shared by all cells, and the private updates are
performed conditionally on that same sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart

open Reference Terminal MeasureTheory Filter Finset
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open scoped Classical Topology

variable {A : Type} [Fintype A] {r N : ℕ} {d : Site} {M : ℕ}
    {T : Site → Word A r → Law A}

theorem one_weight (Q : Recovery.Letter.Sensor A d M)
    (σ : SpinConfiguration 2) (v : Word A N) :
    (Tree.one Q r T).output.weight v σ =
      ∑ w, Q.weight w σ * (Tree.transition T w).mass v := by
  change ((Tree.one Q r T).output.array N σ).mass v = _
  rw [← (Tree.one Q r T).step_independent,Law.bind_mass,Law.mean]
  refine (Fintype.sum_equiv (Tree.group A N r) _ _ fun w => ?_).symm
  rw [← Tree.grouped_mass Q σ w]
  rfl

theorem one_mass (Q : Recovery.Letter.Sensor A d M)
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : Word A N) :
    (Tree.one Q r T).output.mass ν v =
      ∑ w, Q.mass ν w * (Tree.transition T w).mass v := by
  simp only [Recovery.Letter.Sensor.mass,one_weight]
  rw [integral_finsetSum _ (fun w _ =>
    ((Q.weight_test w).integrable ν.toMeasure).mul_const ((Tree.transition T w).mass v))]
  simp only [integral_mul_const]

theorem mass_eq {e : Site} {L : ℕ} {P : Recovery.Letter.Sensor A d M}
    {Q : Recovery.Letter.Sensor A e L} (h : ∀ σ, P.read σ = Q.read σ)
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : Word A N) :
    P.mass ν v = Q.mass ν v := by
  apply integral_congr_ae
  refine .of_forall fun σ => ?_
  simp only [Recovery.Letter.Sensor.weight,Recovery.Letter.Sensor.array,h σ]

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {K : Channel (width r) A} (hc : Mixing.Interior K)

theorem push (p : Letters A) (v : Word A N) :
    entries (K.push p) (box N) v =
      ∑ w, entries p (box (Tree.combine N r)) w * (Tree.transition (rule hc) w).mass v := by
  have h := Tree.integral_report (K := rule hc)
    (integrable_const (μ := p.toMeasure) (1:ℝ)) v
  simp only [one_mul,setIntegral_const,smul_eq_mul,mul_one] at h
  exact (K.entries_push p (box N) v).trans h

variable {ι : Type} {l : Filter ι} {p : Letters A}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {c : ι → Site} {L : ι → ℕ}
    {Q : ∀ i, Recovery.Letter.Sensor A (c i) (L i)}

def Samples (l : Filter ι) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (Q : ∀ i, Recovery.Letter.Sensor A (c i) (L i)) (p : Letters A) : Prop :=
  ∀ N (v : Word A N), Tendsto (fun i => (Q i).mass ν v) l (𝓝 (entries p (box N) v))

theorem Samples.next (h : Samples l ν Q p) :
    Samples l ν (fun i => (Tree.one (Q i) r (rule hc)).output) (K.push p) := by
  intro N v
  simp only [one_mass,push hc]
  exact tendsto_finsetSum _ fun w _ => (h _ w).mul_const _

theorem Samples.iterate (h : Samples l ν Q p) (t : ℕ) :
    Samples l ν (fun i => (Tree.iterate (rule hc) (Q i) t).output) (K.push^[t+1] p) := by
  induction t with
  | zero => exact h.next hc
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    intro N v
    refine (ih.next hc N v).congr fun i => mass_eq (fun σ => ?_) ν v
    rw [Tree.iterate_read,Function.iterate_succ_apply']
    change Tree.push (rule hc) ((Tree.iterate (rule hc) (Q i) t).output.read σ) = _
    rw [Tree.iterate_read]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart
