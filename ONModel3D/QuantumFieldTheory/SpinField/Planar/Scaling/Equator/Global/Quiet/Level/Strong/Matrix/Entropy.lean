module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Matrix.Trial
public import UniqueCFT.Entropy.WordContinuity
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! The entropy on an auxiliary matrix of fixed size converges. In its
canonical chart the density is exactly the Gram matrix, transposed by
the convention for matrix units. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong

open Filter Set Equator.Loop.Time.Light
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.Amplification
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)] {U : Ultrafilter ι}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : H →ₗᵢ[ℂ] Ultra.Space U E} {A : VonNeumannAlgebra H}
    {D : ∀ i, VonNeumannAlgebra (E i)}

variable {d : ℕ} [NeZero d] {Ω : H} {X : Ultra.sections E}

theorem auxiliary_unit (hΩ : ‖Ω‖ = 1) (a b : Fin d) :
    (ancillaChart hΩ).unit a b = matrixUnit a b := by
  change scalarBlocks H (Matrix.single a b 1) = _
  refine entry_ext fun i j => ?_
  rw [scalarBlocks,entry_blocks,matrixUnit_entry,Matrix.single_apply]
  by_cases h : i = a ∧ j = b
  · have hh : a = i ∧ b = j := ⟨h.1.symm,h.2.symm⟩
    rw [ite_eq_left h,ite_eq_left hh,one_smul]
  have hh : ¬(a = i ∧ b = j) := fun hh => h ⟨hh.1.symm,hh.2.symm⟩
  rw [ite_eq_right h,ite_eq_right hh,zero_smul]

theorem auxiliary_density (hΩ : ‖Ω‖ = 1) (x : Space (Fin d) H) (a b : Fin d) :
    (ancillaChart hΩ).density x a b = ⟪x b,x a⟫_ℂ := by
  change expect x ((ancillaChart hΩ).unit b a) = _
  rw [auxiliary_unit,expect_apply,matrixUnit_apply,inner_put_right]

theorem auxiliary_entropy {n : ι → ℕ} (hn : Tendsto n U atTop)
    (hΩ : ‖Ω‖ = 1) (hx : ∀ i, ‖X.val i‖ = 1)
    {x : Space (Fin d) H} {Y : Ultra.sections (fun i => Space (Fin d) (E i))}
    (hY : Ultra.vector U Y = amplify (Fin d) hn J x) :
    Tendsto (fun i => factorEntropy (Y.val i) (ancilla (Fin d) (E i))) U
      (𝓝 (factorEntropy x (ancilla (Fin d) H))) := by
  let M (i : ι) := (ancillaChart (n := d) (hx i)).density (Y.val i)
  let B := (ancillaChart (n := d) hΩ).density x
  have hm : Tendsto M U (𝓝 B) := by
    refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
    simp only [M,B,auxiliary_density]
    exact inner_limit (realize_component hn hY b) (realize_component hn hY a)
  let g (C : Matrix (Fin d) (Fin d) ℂ) :=
    -(cfc (fun t : ℝ => t * Real.log t) C).trace.re
  have hc : ContinuousOn g {C | C.IsHermitian} := by
    have ht : ContinuousOn (fun C : Matrix (Fin d) (Fin d) ℂ =>
        cfc (fun t : ℝ => t * Real.log t) C) {C | C.IsHermitian} :=
      ContinuousOn.cfc_of_mem_nhdsSet _ (s := Set.univ) univ_mem
        continuousOn_id (fun _ h => Matrix.isHermitian_iff_isSelfAdjoint.mp h)
        Real.continuous_mul_log.continuousOn
    have tr : Continuous (fun C : Matrix (Fin d) (Fin d) ℂ => C.trace.re) :=
      Complex.continuous_re.comp continuous_id.matrix_trace
    exact (tr.comp_continuousOn ht).neg
  have hB : B.IsHermitian := (ancillaChart hΩ).density_hermitian _
  have hi (i) : (M i).IsHermitian := (ancillaChart (hx i)).density_hermitian _
  have he (i) : factorEntropy (Y.val i) (ancilla (Fin d) (E i)) = g (M i) :=
    (ancillaChart (hx i)).entropy_trace _
  simp_rw [he]
  rw [show factorEntropy x (ancilla (Fin d) H) = g B from (ancillaChart hΩ).entropy_trace _]
  exact (hc B hB).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hm,.of_forall hi⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong
