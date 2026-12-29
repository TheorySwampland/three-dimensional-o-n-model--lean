module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Spatial.Tower
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Spatial.Evaluation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Report
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Tactic.Positivity

/-! Neither the projection to a finite word nor the posterior between
two different letter laws increases a moment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Transport

open Filter Finset MeasureTheory Reference
open Meet Meet.Reading Meet.Reading.Orbit
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {b : ℕ} {K : Channel b A}

theorem localize_moment (hq : ∀ S x, 0 < entries q S x) (S : Finset Site) (f : Hilbert q)
    (n : ℕ) (hn : 1 ≤ n) :
    eLpNorm ((Hilbert.sample q hq).localize S f) n q.toMeasure ≤ eLpNorm f n q.toMeasure := by
  rw [eLpNorm_congr_ae (Spatial.localize_ae hq S f)]
  exact eLpNorm_condExp_le_eLpNorm _ (by exact_mod_cast hn)

private theorem reverse_bound (Q : Sample (Hilbert.tests q) q) (P : Sample (Hilbert.tests p) p)
    (hk : K.push q = p) (S : Finset Site) (f : Hilbert q) (n : ℕ) :
    ∑ y, entries p S y * ‖Reverse.average K q S Q y f‖^n ≤
      ∑ x, entries q (K.support S) x * ‖Q.average (K.support S) x f‖^n := by
  let Z := fun x => Q.average (K.support S) x f
  let W := Reverse.joint K q S
  have hv : ConvexOn ℝ Set.univ (fun u : ℝ => ‖u‖ ^ n) :=
    convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) n
  refine le_trans (b := ∑ y, ∑ x, W x y * ‖Z x‖^n) (sum_le_sum fun y _ => ?_) ?_
  · have he : ∑ x, W x y = entries p S y := by rw [Reverse.coarse,hk]
    have hz := P.positive S y
    have hj := hv.map_centerMass_le (p := Z) (w := fun x => W x y)
      (t := univ) (fun x _ => Reverse.joint_nonneg K q S x y) (he.symm ▸ hz)
      (fun _ _ => Set.mem_univ _)
    simp only [centerMass,Function.comp_apply,smul_eq_mul,he] at hj
    have hc : ∑ x, W x y * Z x = entries p S y * Reverse.average K q S Q y f :=
      (Reverse.pair S Q hk P y f).symm
    rw [hc,inv_mul_cancel_left₀ hz.ne'] at hj
    exact (mul_le_mul_of_nonneg_left hj hz.le).trans_eq (mul_inv_cancel_left₀ hz.ne' _)
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,W,Reverse.fine,Z,le_refl]

variable [Nonempty A]

theorem posterior_moment (hq : ∀ S x, 0 < entries q S x) (hk : K.push q = p) (f : Hilbert q)
    (n : ℕ) (hn : 1 ≤ n) :
    eLpNorm (Reverse.posterior (Hilbert.sample q hq) hk f) n p.toMeasure ≤
      eLpNorm f n q.toMeasure := by
  let Q := Hilbert.sample q hq
  let P := Hilbert.sample p (Reverse.positive hk)
  have hs (S : Finset Site) :
      eLpNorm (Reverse.stage Q K p S f) n p.toMeasure ≤ eLpNorm f n q.toMeasure := by
    refine le_trans ?_ (localize_moment hq (K.support S) f n hn)
    rw [Reverse.stage,Reverse.box_apply,Sample.localize_apply,Sample.projection,
      LocalTest.table_moment p S _ n hn,LocalTest.table_moment q (K.support S) _ n hn]
    apply ENNReal.ofReal_le_ofReal
    exact Real.rpow_le_rpow (sum_nonneg fun x _ => mul_nonneg (P.positive S x).le
      (pow_nonneg (norm_nonneg _) _)) (reverse_bound Q P hk S f n) (by positivity)
  have ht := tendstoInMeasure_of_tendsto_Lp (Reverse.convergence Q hk f)
  exact eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall fun j => hs (cubes.box j)) ht
    (fun _ => (Lp.memLp _).aestronglyMeasurable)

theorem tower_moment {r : ℕ} {K : Channel (Stress.Fixed.Construction.Mesh.Root.Block.width r) A}
    {q : ℕ → Letters A} (hq : ∀ i S x, 0 < entries (q i) S x) (f : Hilbert (q 0)) (t : ℕ)
    (hs : ∀ i < t, K.push (q i) = q (i+1)) (n : ℕ) (hn : 1 ≤ n) :
    eLpNorm (Spatial.tower hq f t hs) n (q t).toMeasure ≤ eLpNorm f n (q 0).toMeasure := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    exact (posterior_moment (hq t) (hs t (Nat.lt_succ_self _)) _ n hn).trans
      (ih fun i hi => hs i (Nat.lt_succ_of_lt hi))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Transport
