module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Matrix.Entropy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Matrix.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Ultra.Matrix
public import UniqueCFT.Entropy.WordPurifies
import Mathlib.Tactic.Linarith

/-! Two-sided convergence of mutual information for a fixed auxiliary
matrix. The lower bound at the complementary algebra gives the upper
bound at the original one by purification. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong

open Filter Equator.Loop.Time.Light
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.Amplification
open scoped Topology

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)] {U : Ultrafilter ι}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : H →ₗᵢ[ℂ] Ultra.Space U E} {A : VonNeumannAlgebra H}
    {D : ∀ i, VonNeumannAlgebra (E i)}

variable {d : ℕ} [NeZero d] {n : ι → ℕ} (hn : Tendsto n U atTop)
    {Ω : H} {X : Ultra.sections E} {x : Space (Fin d) H}
    {Y : Ultra.sections (fun i => Space (Fin d) (E i))}

theorem auxiliary_pure (hΩ : ‖Ω‖ = 1) (A : VonNeumannAlgebra H) (hv : ‖x‖ = 1) :
    mutualInfo x (ancilla (Fin d) H) (Amplification.lift (Fin d) A) +
      mutualInfo x (ancilla (Fin d) H) (Amplification.lift (Fin d) A.commutant) =
        2 * factorEntropy x (ancilla (Fin d) H) := by
  rw [← cap_copies]
  exact (ancilla_factor d hΩ).purification hv (apart_ancilla _ _)

theorem Local.auxiliary_lower (h : Local J A D) (hΩ : ‖Ω‖ = 1)
    (hx : ∀ i, ‖X.val i‖ = 1) (hY : Ultra.vector U Y = amplify (Fin d) hn J x)
    (hv : ‖x‖ = 1) (hy : ∀ i, ‖Y.val i‖ = 1)
    {r : ℝ} (hr : r < mutualInfo x (ancilla (Fin d) H) (Amplification.lift (Fin d) A)) :
    ∀ᶠ i in U, r < mutualInfo (Y.val i) (ancilla (Fin d) (E i)) (Amplification.lift (Fin d) (D i)) :=
  (local_ancilla hn (Fin d) J).mutual_lower hn (h.copies hn (Fin d)) hY hy
    ((ancilla_factor d hΩ).integrable hv (apart_ancilla _ _).symm)
    (fun i => (ancilla_factor d (hx i)).integrable (hy i) (apart_ancilla _ _).symm) hr

theorem Local.auxiliary_limit (h : Local J A D)
    (hc : Local J A.commutant (fun i => (D i).commutant)) (hΩ : ‖Ω‖ = 1)
    (hx : ∀ i, ‖X.val i‖ = 1) (hY : Ultra.vector U Y = amplify (Fin d) hn J x)
    (hv : ‖x‖ = 1) (hy : ∀ i, ‖Y.val i‖ = 1) :
    Tendsto (fun i =>
      mutualInfo (Y.val i) (ancilla (Fin d) (E i)) (Amplification.lift (Fin d) (D i))) U
      (𝓝 (mutualInfo x (ancilla (Fin d) H) (Amplification.lift (Fin d) A))) := by
  refine tendsto_order.mpr ⟨fun _ hr => h.auxiliary_lower hn hΩ hx hY hv hy hr,?_⟩
  intro r hr
  let ε := (r - mutualInfo x (ancilla (Fin d) H) (Amplification.lift (Fin d) A))/2
  have hp : 0 < ε := half_pos (sub_pos.mpr hr)
  have he := (auxiliary_entropy hn hΩ hx hY).const_mul (2:ℝ)
  have hb := hc.auxiliary_lower hn hΩ hx hY hv hy (sub_lt_self _ hp)
  filter_upwards [hb,he.eventually_lt_const (lt_add_of_pos_right _ hp)] with i hi ht
  unfold ε at hi ht
  linarith only [hi,ht,auxiliary_pure hΩ A hv,auxiliary_pure (hx i) (D i) (hy i)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong
