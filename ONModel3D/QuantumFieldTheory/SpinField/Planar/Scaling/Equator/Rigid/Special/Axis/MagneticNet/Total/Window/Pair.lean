module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Window.Moment
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SlabTrace
import Mathlib.Topology.Sequences

/-! Mixed cutoff schedules give the Gram entries for words with independent time windows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe.Traces

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian Margin
open Critical.Vacuum (moment)
open QFTInfra.WightmanAxiom
open Recovery.Plane (Realization space vacuum)
open Equator.Loop.Time
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)} {q : ℝ}
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hM : Reconstructs Q M W)
    (hq : 1 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ x > (0:ℝ), line Q x ≤ line Q 1 * x ^ (-q))
    (T : Traces hM.1)

local notation "H" => physical_clock r hν hS ha hl hn hu hv ht he

include hp hQ hq h₂ hy hd

private theorem productWindow_pair_schedules (u v : List Slice) {j k : ℕ → ℕ}
    (hj : Tendsto j atTop atTop) (hk : Tendsto k atTop atTop) :
    Tendsto (fun n => ⟪T.productWindow H (j n) u (vacuum Q),T.productWindow H (k n) v (vacuum Q)⟫_ℂ)
      atTop (𝓝 (moment W ((u.reverse ++ v).map Slice.entry))) := by
  let b := Fin.append u.reverse.get v.get
  let c (n : ℕ) : Fin (u.reverse.length + v.length) → ℝ :=
    Fin.append (fun _ => (j n : ℝ)+1) (fun _ => (k n : ℝ)+1)
  have hc (n i) : 0 < c n i := by
    induction i using Fin.addCases <;> simp only [c,Fin.append_left,Fin.append_right] <;> exact level_pos _
  have h₁ (n i) : 1 ≤ c n i := by
    induction i using Fin.addCases <;> simp only [c,Fin.append_left,Fin.append_right] <;>
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have htop (i) : Tendsto (fun n => c n i) atTop atTop := by
    induction i using Fin.addCases <;> simp only [c,Fin.append_left,Fin.append_right]
    · exact level_top.comp hj
    · exact level_top.comp hk
  have hlim := T.window_word_limit r hν hS ha hl hn hu hv ht he hp hQ hM hq h₂ hy hd b c hc h₁ htop
  have hb : (List.ofFn fun i => (b i).entry) = (u.reverse ++ v).map Slice.entry := by
    change List.ofFn (Slice.entry ∘ b) = _
    rw [← List.map_ofFn]
    unfold b
    rw [List.ofFn_fin_append,List.ofFn_get,List.ofFn_get]
  rw [hb] at hlim
  refine hlim.congr fun n => ?_
  have hlst : (List.ofFn fun i => T.pulseWindow H (b i) (hc n i)) =
      (List.ofFn fun i => T.pulseWindow H (u.reverse.get i) (level_pos (j n))) ++
      (List.ofFn fun i => T.pulseWindow H (v.get i) (level_pos (k n))) := by
    rw [← List.ofFn_fin_append]
    apply congrArg List.ofFn
    funext i
    induction i using Fin.addCases <;> simp only [b,c,Fin.append_left,Fin.append_right]
  have hlist (w : List Slice) (m : ℕ) :
      (List.ofFn fun i => T.pulseWindow H (w.get i) (level_pos m)) =
        w.map (fun b => T.pulseWindow H b (level_pos m)) := by
    simpa only [List.map_ofFn,Function.comp_def] using
      congrArg (List.map fun b => T.pulseWindow H b (level_pos m)) (List.ofFn_get w)
  rw [hlst,hlist,hlist,List.prod_append]
  change ⟪vacuum Q,(T.productWindow H (j n) u.reverse * T.productWindow H (k n) v) (vacuum Q)⟫_ℂ = _
  rw [← T.productWindow_star,ContinuousLinearMap.star_eq_adjoint,mul_apply_eq_comp,
    ContinuousLinearMap.adjoint_inner_right]

/-- The product-filter limit retains the Gram entry when both cutoffs are sent to infinity independently. -/
theorem productWindow_pair_limit (u v : List Slice) :
    Tendsto (fun nm : ℕ × ℕ => ⟪T.productWindow H nm.1 u (vacuum Q),T.productWindow H nm.2 v (vacuum Q)⟫_ℂ)
      atTop (𝓝 (moment W ((u.reverse ++ v).map Slice.entry))) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro j hj
  exact T.productWindow_pair_schedules r hν hS ha hl hn hu hv ht he hp hQ hM hq h₂ hy hd u v
    (Margin.natPair_fst_tendsto.comp hj) (Margin.natPair_snd_tendsto.comp hj)

theorem productWindow_cauchy (w : List Slice) : CauchySeq (fun n => T.productWindow H n w (vacuum Q)) := by
  apply Margin.cauchy_of_inner_limit
  exact (Complex.continuous_re.tendsto _).comp
    (T.productWindow_pair_limit r hν hS ha hl hn hu hv ht he hp hQ hM hq h₂ hy hd w w)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe.Traces
end
