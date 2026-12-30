module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Probe.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Probe.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Coordinates
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Uniform
import Mathlib.Tactic.Positivity

/-! The rows of a finite probe act on arbitrary directions by
linearity. Evaluation and summation commute on a decaying kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal

open Filter Finset MeasureTheory Reference Contact
open Selection.Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {h : ∀ S x, 0 < entries q S x}
    {I : Type} [Fintype I] {κ d D : ℝ}


def probeRow (h : ∀ S x, 0 < entries q S x) (hh : Homogeneous q)
    (L : (I → ℝ) →ₗ[ℝ] Hilbert q) (j : Probe.Index A) : (I → ℝ) →L[ℝ] ℝ :=
  (Pi.basisFun ℝ I).constrL fun i => Probe.read hh j (canon h (L (Pi.single i 1)))

theorem row_single (hh : Homogeneous q) (L : (I → ℝ) →ₗ[ℝ] Hilbert q) (j : Probe.Index A) (i : I) :
    probeRow h hh L j (Pi.single i 1) = Probe.read hh j (canon h (L (Pi.single i 1))) := by
  unfold probeRow
  exact (Pi.basisFun ℝ I).constrL_basis _ i

theorem probe_empty (hκ : 0 < κ) (hp : Lower q κ) (hh : Homogeneous q) (j : Probe.Index A) :
    Probe.read hh j (canon h 0) = 0 := by
  have he : canon h 0 = 0 := map_zero (coefficients h)
  have hu := Probe.smul hκ hp hh j one_pos (canon_zero_decays h 2 1) 0
  simpa only [he,zero_smul,zero_mul] using hu

theorem probe_finite {J : Type} (hκ : 0 < κ) (hp : Lower q κ) (hh : Homogeneous q)
    (j : Probe.Index A) (hd : 0 < d) {X : J → Hilbert q} {F : J → ℝ}
    (hf : ∀ n, Decays q 2 d (F n) (canon h (X n))) (S : Finset J) :
    Probe.read hh j (canon h (∑ n ∈ S, X n)) = ∑ n ∈ S, Probe.read hh j (canon h (X n)) := by
  induction S using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty,probe_empty hκ hp]
  | @insert i S hi ih =>
    have he (x y) : canon h (x+y) = canon h x + canon h y := map_add (coefficients h) x y
    have hS := finite_decays h S (show 1 ≤ 2 by decide) (fun n _ => hf n)
    rw [sum_insert hi,sum_insert hi,he,Probe.add hκ hp hh j hd (hf i) hS,ih]

theorem row_apply (hκ : 0 < κ) (hp : Lower q κ) (hh : Homogeneous q)
    (j : Probe.Index A) (hd : 0 < d) {L : (I → ℝ) →ₗ[ℝ] Hilbert q}
    (hf : ∀ i, Decays q 2 d D (canon h (L (Pi.single i 1)))) (x : (I → ℝ)) :
    probeRow h hh L j x = Probe.read hh j (canon h (L x)) := by
  have he (i) : canon h (x i • L (Pi.single i 1)) = x i • canon h (L (Pi.single i 1)) :=
    map_smul (coefficients h) (x i) _
  have hX (i) : Decays q 2 d (|x i| * D) (canon h (x i • L (Pi.single i 1))) := by
    rw [he]
    exact (hf i).scale _
  rw [probeRow,Module.Basis.constrL_apply,span_basis L x,probe_finite hκ hp hh j hd hX]
  refine sum_congr rfl fun i _ => ?_
  rw [he,Probe.smul hκ hp hh j hd (hf i)]
  rfl

theorem row_summable (hκ : 0 < κ) (hp : Lower q κ) (hh : Homogeneous q)
    (j : Probe.Index A) {L : ℕ → (I → ℝ) →ₗ[ℝ] Hilbert q} (hL : ColumnBounds h L) :
    Summable fun n => ‖probeRow h hh (L n) j‖ := by
  obtain ⟨d,hd,F,hF,hF₀,hf⟩ := hL.operator 1 one_pos
  obtain ⟨C,hC,hb⟩ := Probe.bound hκ hd j
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (hF.mul_left C)
  intro n
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC.le (hF₀ n)) fun x => ?_
  obtain ⟨δ,hδ,_,_,hL⟩ := hL 1 one_pos
  rw [row_apply hκ hp hh j hδ (hL n),Real.norm_eq_abs,mul_assoc]
  exact hb hp hh (hf n x)

theorem probe_series (hκ : 0 < κ) (hp : Lower q κ) (hh : Homogeneous q)
    (j : Probe.Index A) {L : ℕ → (I → ℝ) →ₗ[ℝ] Hilbert q} (hL : ColumnBounds h L)
    (w : ℕ → (I → ℝ)) (hw : ∃ B : ℝ, ∀ n, ‖w n‖ ≤ B) :
    (∑' n, probeRow h hh (L n) j (w n)) = Probe.read hh j (canon h (∑' n, L n (w n))) := by
  have hs : Summable fun n => probeRow h hh (L n) j (w n) := by
    obtain ⟨B,hB⟩ := hw
    exact Summable.of_norm_bounded ((row_summable hκ hp hh j hL).mul_right B)
      fun n => ((probeRow h hh (L n) j).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hB n) (norm_nonneg _))
  refine tendsto_nhds_unique hs.hasSum.tendsto_sum_nat ?_
  have hx := hL.series w hw
  obtain ⟨d,hd,F,hF,hf⟩ := hx 1 one_pos
  let V (m) := ∑ n ∈ range m, L n (w n)
  have hV (m) : Decays q 2 d (∑' n, F n) (canon h (V m)) :=
    (finite_decays h (range m) (by decide : 1 ≤ 2) (fun n _ => hf n)).mono le_rfl le_rfl
      (hF.sum_le_tsum _ (fun n _ => (hf n).nonneg))
  have ht : Words atTop (fun _ : ℕ => q) q := fun _ _ => tendsto_const_nhds
  refine (Probe.tendsto hκ hp hh (fun _ => hp) (fun _ => hh) j hd ht (.of_forall hV)
    (fun r y => ((coeff_continuous h r y).tendsto _).comp hx.summable.hasSum.tendsto_sum_nat)).congr
    fun m => ?_
  unfold V
  rw [probe_finite hκ hp hh j hd hf]
  obtain ⟨δ,hδ,_,_,hg⟩ := hL 1 one_pos
  exact sum_congr rfl fun n _ => (row_apply hκ hp hh j hδ (hg n) (w n)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal
end
