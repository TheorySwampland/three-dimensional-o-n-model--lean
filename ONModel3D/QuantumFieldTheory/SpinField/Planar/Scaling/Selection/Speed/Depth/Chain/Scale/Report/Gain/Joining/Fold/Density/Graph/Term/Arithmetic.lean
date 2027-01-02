module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Term.Mobile
import Mathlib.Tactic.Ring

/-! Allocate half the available exponential weight to either factor of a product. Finitely many open branches or colors always share the same window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term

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

open Real (exp)


variable {D : Budget P} {K H : Table.Map F.Tone → P → ℝ} {T U : Sample X P}

theorem Budget.split (D : Budget P) (ε : ℝ) (p : P) :
    D.fee (ε/2) p * D.fee (ε/2) p = D.fee ε p := by
  rw [Budget.fee,Budget.fee,← Real.exp_add]
  ring_nf

theorem Mobile.product (h : Mobile l w v q D K T) (h' : Mobile l w v q D H U)
    (hw : PositiveScale l w) :
    Mobile l w v q D (fun z p => K z p * H z p) (fun s n x p => T s n x p * U s n x p) := by
  intro ε hε
  obtain ⟨A,B,W,hA,hB,hm,hs,hr⟩ := h (half_pos hε)
  obtain ⟨A',B',W',hA',hB',hm',hs',hr'⟩ := h' (half_pos hε)
  refine ⟨_,_,_,Series.bounded Flow.times hA hA',Line.bilinear Flow.times hw hB hB',
    (hm.left _ hA').trans (hm'.right _ hB.bounded),?_,?_⟩
  · intro z p
    rw [Flow.times_apply,hs,hs',mul_mul_mul_comm,Budget.split]
  intro C
  filter_upwards [hr C,hr' C] with s h₁ h₂ n i hi x p hp hd
  rw [Series.diag,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,mul_sum]
  refine (map_sum (Table.eval p) _ _).trans ?_
  refine sum_congr rfl fun k hk => ?_
  have hk' := (Nat.le_of_lt_succ (mem_range.mp hk)).trans hi
  refine (congrArg₂ (· * ·) (h₁ n k hk' x p hp hd)
    (h₂ n (i-k) ((Nat.sub_le i k).trans hi) x p hp hd)).trans ?_
  rw [mul_mul_mul_comm,Budget.split]

theorem Mobile.add (h : Mobile l w v q D K T) (h' : Mobile l w v q D H U) :
    Mobile l w v q D (fun z p => K z p + H z p) (fun s n x p => T s n x p + U s n x p) := by
  intro ε hε
  obtain ⟨A,B,W,hA,hB,hm,hs,hr⟩ := h hε
  obtain ⟨A',B',W',hA',hB',hm',hs',hr'⟩ := h' hε
  refine ⟨_,_,_,bounded_add hA hA',hB.add hB',hm.add hm',?_,?_⟩
  · intro z p
    change W z p + W' z p = _
    rw [hs,hs',mul_add]
  intro C
  filter_upwards [hr C,hr' C] with s h₁ h₂ n i hi x p hp hd
  change A s i (fun _ => x) p + A' s i (fun _ => x) p = _
  rw [map_add (coeff i),mul_add]
  exact congrArg₂ (· + ·) (h₁ n i hi x p hp hd) (h₂ n i hi x p hp hd)

theorem Mobile.zero (l : Filter ℕ) (w : ℕ → ℝ) (v : Family ℕ X X)
    (q : Family ℕ X (Table.Map F.Tone)) (D : Budget P) :
    Mobile l w v q D (fun _ _ => 0) (fun _ _ _ _ => 0) := by
  intro ε _
  have ha : BoundedCoeff l (0 : Family ℕ X (Table.Map P)) := by
    intro n
    exact Asymptotics.IsBigO.of_bound 0 (.of_forall fun s => by simp)
  refine ⟨0,0,fun _ => 0,ha,⟨ha,?_⟩,Modulo.refl _ _,?_,?_⟩
  · intro y _
    refine Agree.eq fun m => .of_forall fun z => ?_
    simp only [values,jet_eq_sum,term,Function.comp_apply,Pi.zero_apply,
      FormalMultilinearSeries.zero_apply,_root_.zero_apply,sum_const_zero]
  · intro z p
    rw [mul_zero]
    rfl
  intro C
  refine .of_forall fun s n i _ x p _ _ => ?_
  rw [map_zero,mul_zero]
  rfl

theorem Mobile.sum {ι : Type} (S : Finset ι)
    (A : ι → Table.Map F.Tone → P → ℝ) (M : ι → Sample X P)
    (h : ∀ i ∈ S, Mobile l w v q D (A i) (M i)) :
    Mobile l w v q D (fun z p => ∑ i ∈ S, A i z p) (fun s n x p => ∑ i ∈ S, M i s n x p) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact Mobile.zero l w v q D
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact Mobile.add (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term
end
