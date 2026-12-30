module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Closure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Bright
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Slit.Kernel
import Mathlib.Tactic.Linarith

/-! A single sequence of finite-rank positive slits realizes the
whole physical operator. The countable test list can be chosen once
and both orientations then extend by the same contraction estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Slit

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum predict)
open Cross.Plane (State heat rep value)
open Transfer (plane)
open Rank (Patch element)
open Positive.Opposite (reverse)
open FixedCenter.Large.Projection (lift inner_lift)
open InnerProductSpace (rankOne)
open ContinuousLinearMap (adjoint)
open Stiffness.Markov (upper lower reindex mirror)

variable {h : ℕ} {X Y : Observable}

open Selection.Threshold (Fiber)
open Cone (Realizes Acts Member)
open TopologicalSpace (denseSeq denseRange_denseSeq)

variable {ι : Type*} {l : Filter ι} {u : Ultrafilter ι}
    {P : Fiber} {F : Cross.Frame P l} {v w : ι → State} {x y : P.E}
    {N : ι → ℕ} {a : ℝ} {χ : P.Charge}

theorem distance (hv : Realizes F v x) (hw : Realizes F w y) :
    Tendsto (fun i => dist (v i) (w i)) l (𝓝 (dist x y)) := by
  have hm (z : State) : (-1:ℝ) • z = -z := neg_one_smul ℝ z
  simpa only [Cross.Plane.embed.norm_map,hm,neg_one_smul,← sub_eq_add_neg,dist_eq_norm] using
    (hv.add (hw.scale (-1))).norm

private theorem contract {A : State →L[ℝ] State} (h : ‖A‖ ≤ 1) (s t : State) :
    dist (A s) (A t) ≤ dist s t := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact (A.le_of_opNorm_le h _).trans_eq (one_mul _)

private theorem extend {A B : ι → State →L[ℝ] State} {T : P.E →L[ℝ] P.E}
    (h : ∀ v x, Realizes F v x → Realizes F (fun i => B i (v i)) (T x))
    (ha : ∀ᶠ i in l, ‖A i‖ ≤ 1) (hb : ∀ i, ‖B i‖ ≤ 1)
    {d : ℕ → P.E} (hd : DenseRange d)
    {z : ℕ → ι → State} (hz : ∀ k, Realizes F (z k) (d k))
    (ht : ∀ k, Tendsto (fun i => dist (A i (z k i)) (B i (z k i))) l (𝓝 0))
    (v : ι → State) (x : P.E) (hv : Realizes F v x) :
    Realizes F (fun i => A i (v i)) (T x) := by
  have hl := h v x hv
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨k,hk⟩ := hd.exists_dist_lt x (by positivity : 0 < ε/8)
  have hc := (distance hv (hz k)).eventually_lt_const (show dist x (d k) < ε/4 by linarith)
  filter_upwards [hc,ha,(ht k).eventually_lt_const (by positivity : 0 < ε/4),
    hl.eventually_lt_const (by positivity : 0 < ε/4)] with i hi hi' he he'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  refine (dist_triangle _ (Cross.Plane.embed (B i (v i))) _).trans_lt ?_
  rw [Cross.Plane.embed.dist_map]
  have h₁ := dist_triangle (A i (v i)) (A i (z k i)) (B i (v i))
  have h₂ := dist_triangle (A i (z k i)) (B i (z k i)) (B i (v i))
  have h₃ := contract hi' (v i) (z k i)
  have h₄ := contract (hb i) (z k i) (v i)
  rw [dist_comm (z k i)] at h₄
  linarith only [h₁,h₂,h₃,h₄,hi,he,he']

variable [CompleteSpace P.E] {A : Cross.Frame P (u : Filter ι)} {T : P.E →L[ℝ] P.E}

def Available (A : Cross.Frame P (u : Filter ι)) (χ : P.Charge)
    (N : ι → ℕ) (a : ℝ) (T : P.E →L[ℝ] P.E) : Prop :=
  ∀ z : ℕ → ι → State, (∀ i, z 0 i = origin) → (∀ k, Member A (z k)) →
    ∃ b : Lattice u N a P χ, b.frame = A ∧ b.action = T ∧ b.state = z

structure Lift (A : Cross.Frame P (u : Filter ι)) (N : ι → ℕ) (a : ℝ)
    (T : P.E →L[ℝ] P.E) where
  width : ∀ i, 1 ≤ size a (N i)
  kernel : ∀ i, Kernel (Patch (size a (N i)))
  map : ∀ i, Square.Map (size a (N i))
  good : ∀ᶠ i in u, FiniteRank (kernel i) ∧ Implements (kernel i) (map i) ∧
    ‖map i‖ ≤ 1 ∧ (kernel i).Bound 1
  acts : Acts A (fun i => (extension (width i)).act (map i)) T

theorem Available.lift [TopologicalSpace.SeparableSpace P.E] (h : Available A χ N a T)
    (hn : Tendsto N (u : Filter ι) atTop) (ha : 0 < a)
    (hv : ∀ x, ∃ v, Realizes A v x) (ho : Member A (fun _ => origin)) :
    Nonempty (Lift A N a T) := by
  let d := denseSeq P.E
  choose v hv using fun k => hv (d k)
  let z (k : ℕ) : ι → State := Nat.casesOn k (fun _ => origin) v
  have hm : ∀ k, Member A (z k) := by
    rintro (_|k)
    · exact ho
    exact ⟨d k,hv k⟩
  obtain ⟨b,hb,ht,hs⟩ := h z (fun _ => rfl) hm
  let c := (b.table hn ha).board
  obtain ⟨K,R,hg,hk⟩ := c.clamp.realize (size_large ha hn) c.cyclic
  have he (i : ι) : c.signed i = Split.actual (b.width i) (b.op i) := b.signed hn ha i
  have hy := b.acts
  rw [hb,ht] at hy
  have hm' : ∀ᶠ i in u, ‖(extension (b.width i)).act (R i)‖ ≤ 1 :=
    hg.mono fun i hi => ((extension _).norm _).trans hi.2.2.1
  have hw (i : ι) := Split.norm_actual (b.width i) (b.op i)
  refine ⟨⟨b.width,K,R,hg,?_,?_,hy.cone⟩⟩
  · refine extend hy.forward hm' hw (denseRange_denseSeq P.E) hv fun k => ?_
    have hd := (hk (k+1)).1
    change Tendsto (fun i => dist ((extension (b.width i)).act (R i) (b.state (k+1) i))
      (c.signed i (b.state (k+1) i))) (u : Filter ι) (𝓝 0) at hd
    simp only [hs,he] at hd
    exact hd
  refine extend hy.back (hm'.mono fun i hi => by rw [adjoint.norm_map]; exact hi)
    (fun i => by rw [adjoint.norm_map]; exact hw i) (denseRange_denseSeq P.E) hv fun k => ?_
  have hd := (hk (k+1)).2
  change Tendsto (fun i => dist (adjoint ((extension (b.width i)).act (R i)) (b.state (k+1) i))
    (adjoint (c.signed i) (b.state (k+1) i))) (u : Filter ι) (𝓝 0) at hd
  simp only [hs,he] at hd
  exact hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Slit
end
