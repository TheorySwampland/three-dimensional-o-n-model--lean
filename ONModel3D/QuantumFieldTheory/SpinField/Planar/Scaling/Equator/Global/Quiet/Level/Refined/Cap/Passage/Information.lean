module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Passage.Interval
import Mathlib.Tactic.Linarith

/-! Finiteness and continuity of the exterior information follow by advancing through a finite partition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Passage


open Set Metric Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Level.Read (SlitBound slit_prepared)
open Level.Read.Mix (gain direction norm_direction)
open Refined.Cell (tile index Resolves algebra envelope wide sheets)
open Refined.Transverse (Circles Geometry pack_single)
open scoped Topology ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {Ω x y : H} {X : ℕ → H} {P Q R B E L A : VonNeumannAlgebra H}
    {M : Set ℂ → VonNeumannAlgebra H} {s t C u : ℝ}

structure Information (P Q : VonNeumannAlgebra H) (X : ℕ → H) (x : H) : Prop where
  finite : FiniteInfo x P Q
  all : ∀ n, FiniteInfo (X n) P Q
  limit : Tendsto (fun n => mutualInfo (X n) P Q) atTop (𝓝 (mutualInfo x P Q))

theorem advance (hx : ‖x‖ = 1) (a : Form.Triple P Q E)
    (h : FiniteInfo x Q P) (hc : chargeAt x P (join P Q) E ≠ ⊤) :
    FiniteInfo x Q (join P E) := by
  rw [a.base.symmetry hx a.left a.right a.px a.py a.xy] at hc
  have hd := a.px.join_left a.xy.symm
  exact ((h.swap hx a.px.symm).advance hx (le_join_left ..) hd a.left hc).swap hx hd

theorem Information.step (hx : ‖x‖ = 1) (hu : ∀ n, ‖X n‖ = 1)
    (a : Form.Triple P Q E) (h : Information Q P X x) (hc : Charge P (join P Q) E X x) :
    Information Q (join P E) X x := by
  have hi := advance hx a h.finite hc.finite
  have hj n := advance (hu n) a (h.all n) (hc.all n)
  refine ⟨hi,hj,?_⟩
  have he := (Parity.difference hx a hi).2
  rw [Parity.delta] at he
  have hh := hc.limit.add h.limit
  rw [he,sub_add_cancel] at hh
  refine hh.congr fun n => ?_
  have ht := (Parity.difference (hu n) a (hj n)).2
  rw [Parity.delta] at ht
  rw [ht,sub_add_cancel]

theorem scalar (hx : ‖x‖ = 1) (hp : Approximable P) (hd : Apart P P) (ha : Apart P Q) :
    FiniteInfo x Q P ∧ mutualInfo x Q P = 0 := by
  have hi : FiniteInfo x Q P := by
    refine UniqueCFT.Entropy.Pulse.Short.finite_of_matrices (C := 0) hx hp ha ?_
    intro F hf hl
    have hv := hf.mutual_le_twice hx (ha.mono hl le_rfl)
    rwa [Parity.scalar_entropy hx hf (hd.mono hl hl),mul_zero] at hv
  exact ⟨hi,(mutual_swap hx ha.symm).trans
    (Parity.empty_information hx hp hd ha (hi.swap hx ha.symm))⟩

theorem partition {ι : Type} [DecidableEq ι] {D : Finset ι → VonNeumannAlgebra H}
    (h : Stream B Ω X x C) (m : Valuation.Partition D) (ha : Approximable Q)
    (hx : ∀ U, Apart Q (D U))
    (hc : ∀ (U : Finset ι) (i : ι), i ∉ U → Charge (D U) (join (D U) Q) (D {i}) X x)
    (S : Finset ι) : Information Q (D S) X x := by
  induction S using Finset.induction_on with
  | empty =>
    have ht (y : H) (hy : ‖y‖ = 1) := scalar hy (m.matrix ∅)
      (m.local_comm (Finset.disjoint_empty_left _)) (hx ∅).symm
    refine ⟨(ht x h.unit).1,fun n => (ht _ (h.units n)).1,?_⟩
    rw [(ht x h.unit).2]
    exact tendsto_const_nhds.congr fun n => (ht _ (h.units n)).2.symm
  | @insert i U hu ih =>
    have ht : Form.Triple (D U) Q (D {i}) :=
      ⟨m.matrix _,ha,m.matrix _,(hx _).symm,m.local_comm (Finset.disjoint_singleton_right.mpr hu),hx _⟩
    rw [← Finset.union_singleton,m.union]
    exact ih.step h.unit h.units ht (hc U i hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Passage
end
