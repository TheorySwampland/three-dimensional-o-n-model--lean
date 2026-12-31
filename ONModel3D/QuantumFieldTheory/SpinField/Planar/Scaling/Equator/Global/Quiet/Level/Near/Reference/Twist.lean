module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Reference.Clip
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Reference.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Perturb.Closure
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Word.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Perturb.Mirror
import UniqueCFT.Conformal.Modular.Tomita
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pass the entire perturbation formula to a bounded operator,
using strong convergence on the physical Hilbert space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Reference

open Filter Real UniqueCFT.Modular
open NormedSpace (normalize norm_normalize)
open Perturb (Twist shifted_normalize shifted_charge charge_tendsto)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω η x : H}
    {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}
    {V A W : ℂ → H →L[ℂ] H}

def read (B : H →L[ℂ] H) (x : H) : ℝ := 2*π*Perturb.charge B x

omit [CompleteSpace H] in
theorem read_continuous (B : H →L[ℂ] H) : Continuous (read B) := by
  unfold read Perturb.charge
  fun_prop

private theorem twist (T : Twist h h' (fun z => -V z) A W) (hΩ : ‖Ω‖ = 1) :
    let v := A (π * Complex.I) Ω
    let L := fun x => read (V 0) x - 2*log ‖v‖
    minor M Ω L ∧ Covers M Ω (normalize v) 1 L := by
  intro v L
  let a := log ‖v‖ / π
  let P := T.scalar a
  let J := modularConjugation (standard h h')
  let B := Perturb.shiftedCocycle A a (π * Complex.I)
  have hv : B Ω = normalize v := shifted_normalize A (T.vector_ne_zero hΩ _)
  have hn : ‖B Ω‖ = 1 := by rw [hv]; exact norm_normalize (T.vector_ne_zero hΩ _)
  have he (x : H) (hx : ‖x‖ = 1) :
      2*π*Perturb.charge (Perturb.shiftedOrbit (fun z => -V z) a 0) x = -L x := by
    rw [shifted_charge V a hx]
    unfold L read a
    have hp := pi_ne_zero
    field_simp
    ring
  constructor
  · intro x C hx hp
    have hh := gibbs P hΩ hn hp hx
    rw [he x hx] at hh
    change 0 ≤ price M Ω x + -L x at hh
    linarith only [hh]
  rw [← hv]
  intro Y hY hy
  let Z := Y * J.push B
  have hZ : Z ∈ M.commutant := by
    refine mul_mem hY ?_
    rw [← conjugation_image h h']
    exact J.push_mem_image (P.mem _)
  have hz : Z Ω = Y (B Ω) := by
    unfold Z B
    rw [mul_apply_eq_comp,P.mirror]
  have hi : ‖Z Ω‖ = 1 := by rw [hz]; exact hy
  have hr := remote_chain P hΩ hn hZ hi
  rw [he _ hi,hz] at hr
  have hp := pays hi (bounded hZ le_rfl hi)
  rw [hz] at hp
  refine hp.mono ?_
  change price M (B Ω) (Y (B Ω)) = price M Ω (Y (B Ω)) + -L (Y (B Ω)) at hr
  linarith only [hr]

theorem strong {V A W : ℕ → ℂ → H →L[ℂ] H} {c : ℝ} {B : H →L[ℂ] H}
    (T : ∀ n, Twist h h' (fun z => -V n z) (A n) (W n)) (hΩ : ‖Ω‖ = 1)
    (hb : ∀ n, ‖V n 0‖ ≤ c) (hB : ∀ x, Tendsto (fun n => V n 0 x) atTop (𝓝 (B x)))
    (hz : Tendsto (fun n => A n (π * Complex.I) Ω) atTop (𝓝 η)) (he : η ≠ 0) :
    minor M Ω (fun x => read B x - 2*log ‖η‖) ∧
    Covers M Ω (normalize η) 1 (fun x => read B x - 2*log ‖η‖) := by
  let v := fun n => A n (π * Complex.I) Ω
  let F := fun n x => read (V n 0) x - 2*log ‖v n‖
  have hF {y : ℕ → H} {x : H} (hy : Tendsto y atTop (𝓝 x)) :
      Tendsto (fun n => F n (y n)) atTop (𝓝 (read B x - 2*log ‖η‖)) := by
    have hc := Words.apply_limit (X := fun n (_ : Unit) => V n 0) (c := fun _ => c)
      (i := ()) hb hy (hB x)
    exact ((charge_tendsto (B := fun n => V n 0) hy hc).const_mul (2*π)).sub
      ((hz.norm.log (norm_ne_zero_iff.mpr he)).const_mul 2)
  refine ⟨minor_limit (F := F) (.of_forall fun n => (twist (T n) hΩ).1)
    (fun x => hF (tendsto_const_nhds (x := x))),?_⟩
  exact covers_limit (F := F) (z := fun n => normalize (v n))
    ((hz.norm.inv₀ (norm_ne_zero_iff.mpr he)).smul hz)
    (.of_forall fun n => norm_normalize ((T n).vector_ne_zero hΩ _))
    hF (.of_forall fun n => (twist (T n) hΩ).2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Reference
end
