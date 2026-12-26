module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Mirror.Surface
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Linear
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Small.Rows
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Endpoint
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Mix

/-! The single linear reading on a full layer and its zero-field mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open MeasureTheory Finset Table.Partition Terminal
open QuantumFieldTheory.SpinField.Critical (spinSymmetric_of_isotropic)

variable {N : ℕ+} {β A ε b : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {R r k : ℕ} {p : ℤ} {M : Mesh A R r p ε}

theorem sum_one (S : Finset Site) (F : (Fin 1 → Site) → ℝ) :
    (∑ x ∈ Fintype.piFinset (fun _ : Fin 1 => S), F x) = ∑ y ∈ S, F (fun _ => y) := by
  symm
  refine sum_bij (fun y _ _ => y) (fun y hy => Fintype.mem_piFinset.mpr (fun _ => hy))
    (fun x _ y _ h => congrFun h 0) (fun x hx => ?_) fun _ _ => rfl
  exact ⟨x 0, Fintype.mem_piFinset.mp hx 0, funext fun a => congrArg x (Subsingleton.elim _ _)⟩

theorem read_single (h : Setting β ν i j) (o : Site) (d : ℕ)
    (H : Site → Site → ℝ) (y : Fin 1 → Site) (σ : SpinConfiguration N) :
    Mirror.Small.reading i j ν R (fun _ => o) (fun _ => d) (fun _ => H) y σ =
      ∑ x ∈ cell o d (y 0), H (y 0) x * signalAt i j ν R x σ := by
  have he : (fun e => cell o d (y e)) = (fun _ : Fin 1 => cell o d (y 0)) :=
    funext fun e => by rw [Subsingleton.elim e 0]
  rw [Mirror.Small.reading, rows, he, sum_one]
  refine sum_congr rfl fun x _ => ?_
  rw [Fin.prod_univ_one, appellAt, Tensor.appell, corrected_eq,
    show (univ : Finset (Fin 1)) = {0} by rfl]
  exact congrArg (H (y 0) x * ·)
    (Mirror.wick_single (spinSymmetric_of_isotropic h.state.isotropic)
      (fun _ : Fin 1 => x) 0 σ)

theorem read_identity (h : Setting β ν i j) (o : Site) (y : Fin 1 → Site) :
    Mirror.Small.reading i j ν R (fun _ => o) (fun _ => 1)
      (fun _ x y => if x = y then 1 else 0) y = signalAt i j ν R (y 0) := by
  funext σ
  rw [read_single h]
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq,
    ite_eq_left (mem_cell_self _ le_rfl _)]

namespace Basis

variable (P : Basis M k b)

theorem read_high (h : Setting β ν i j) {l : Fin M.B} {x : Site} (hx : x ∈ M.S l) :
    Mirror.Small.reading i j ν R (fun _ => origin p) (fun _ => M.d l)
      (fun _ x y => (if x = y then 1 else 0) - P.E (M.d l) x y) (fun _ : Fin 1 => x) =
        signalAt i j ν R x - P.projected (signalAt i j ν R) x := by
  funext σ
  rw [read_single h]
  exact (P.residual_eq _ (i := some l) hx σ).symm

theorem projected_mean (h : Setting β ν i j) (x : Site) :
    state ν.toMeasure (P.projected (signalAt i j ν R) x) = 0 := by
  have he := funext (P.projected_eq (signalAt i j ν R) x)
  rw [he, expectation_state.sum_smul M.whole (P.lowKernel x) (signalAt i j ν R)
    (fun y _ => signal_bound i j ν R y)]
  simp only [Mirror.signal_mean (spinSymmetric_of_isotropic h.state.isotropic),
    mul_zero, sum_const_zero]

end Basis

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
