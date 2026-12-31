module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Combine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Axial.Ward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Reference.Visit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The signed calibration on the same physical visits used
for the mixed three-point table. The choice of the outer
exponent precedes every test and every fixed comparison hole. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Visit

open Filter Critical Real Set NonGaussian Stress.Fixed
open Construction.Mesh (Parameters)
open Selection.Observation.Estimate
open Discrete (Raw vector signal)
open Discrete.Change.Coarse (trajectory)
open Selection.Speed (spacing)
open Peak Peak.Curvature
open Peak.Wall (Table Template)
open Primitive (Control Family)
open Window.Ramp.Budget.Plan.Scale (State growth_of_contact)
open Rigid.Special.Source (primitive_error)
open Rigid.Special.Source.Lattice (Window)
open Rigid.Special.Source.Lattice renaming frame → sampled
open Rigid.Special.Source.Reference (threshold outer)
open Rigid.Special.Source.Reference renaming spread → spanBound
open scoped Topology

variable {ν : State} {k : ℕ} {α κ A ξ t₀ K D d τ β P : ℝ}
    {Y : ℝ → FieldLaw 2} {F O O' : Set (FieldLaw 2)} {f : FieldLaw 2 → ℝ}
    {g : Control} {z : ℕ → Sample} {X : ℝ → ℝ → ℝ → Observable}
    {u : Ultrafilter ℕ}

theorem calibration (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ (k:ℝ))
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Construction.Mesh.Rotation.Control ν R N)
    (hr : Construction.Mesh.Root.Nets.Planes ν α) (hp : Parameters α κ) (hA : 1 < A)
    (hsize : κ*A*3 < 1) (hβ : 0 < β) (hP : 0 < P)
    (hu : Discrete.Change.Rigid.More.Uniform 2 ν (Construction.Mesh.Grid.Window.standard k hk)
      k D β P)
    {W : Template (signal (trajectory ν k hk D α κ A))}
    (h : Table (trajectory ν k hk D α κ A) W α κ ξ t₀ K)
    (hw : Discrete.Common.TensorWindow (trajectory ν k hk D α κ A) ξ)
    {E : Correction Y F O f (signal (trajectory ν k hk D α κ A)) t₀}
    (hξ : E.β+E.β < ξ)
    (hf : Family g ν Y O' (fun t => vector (spacing t) (trajectory ν k hk D α κ A t))
      (signal (trajectory ν k hk D α κ A)) t₀ E.β τ X) (hO : O ⊆ O')
    (hz : ∀ i, Sample.Valid E (z i)) (ht : Tendsto (Sample.depth ∘ z) atTop atTop)
    (hv : Tendsto (Sample.ν ∘ z) atTop (𝓝 0)) (hul : (u : Filter ℕ) ≤ atTop)
    (w : ℕ → Rigid.Special.Source.Lattice.Window) (hd : 0 < d) (hg : 16*d ≤ g.c) :
    let V := fun t => vector (spacing t) (trajectory ν k hk D α κ A t)
    Rigid.Special.Source.Reference.Ward u (sampled ν V X z w) (outer E z d) (Sample.size E ∘ z) := by
  intro V
  let U := trajectory ν k hk D α κ A
  let R := sampled ν V X z w
  let M := fun i => atStep E (z i)
  let y := fun i => d*M i
  let a := Sample.size E ∘ z
  have hA' := (zero_lt_one.trans hA).le
  have hj : Tendsto (fun i => ((z i).j:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun i => (hz i).depth_le) ht
  have hm := tendsto_atStep hz ht
  have hy : Tendsto y atTop atTop := hm.const_mul_atTop hd
  have hsp := span hξ hz ht hd hg
  have hunit : Tendsto (fun i => exp (-(R i).t) / a i) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun i => div_nonneg (exp_pos _).le (hz i).size_pos.le)
      ?_ (primitive_error hz ht hv one_pos)
    filter_upwards [ht.eventually_ge_atTop 0] with i hi
    have hlo : 0 ≤ (z i).L := hi.trans (min_le_left ..)
    have hstep : M i ≤ (z i).j := (min_le_right ..).trans
      ((min_le_left ..).trans (sub_le_self _ hlo))
    rw [one_mul]
    exact div_le_div_of_nonneg_right (exp_le_exp.mpr (neg_le_neg hstep)) (hz i).size_pos.le
  obtain ⟨T⟩ := rate hν
  obtain ⟨C₀,hC₀,hw₀⟩ := windows (g := g) hν hk hp hA' h hw
  obtain ⟨H,hH,hf₀⟩ := uniform_flux T.E hν hk hp hA' h hw hξ hf
  obtain ⟨K₀,pk⟩ := windowPrice hν
  obtain ⟨γ,G,g₀⟩ := growth_of_contact hν Current.bounded_twist (Current.Twist.contact_bounds hν)
  obtain ⟨D₀,hD₀,hc₀⟩ := Gap.Compact.productControl hν Current.bounded_twist
  let e := fun i => exp (-(T.E.α*y i))
  have he : Tendsto (fun i => e i/a i) atTop (𝓝 0) := by
    simpa only [e,a,y,M,Function.comp_apply,mul_assoc] using
      primitive_error hz ht hv (mul_pos T.E.test.gain hd)
  refine Axial.ward (X := R) (R := outer E z d) hν (fun _ => rfl) (hj.mono_left hul)
    (fun i => (hz i).size_pos) (half_pos T.E.test.gain)
    (hunit.mono_left hul) (he.mono_left hul) ?_
  intro B _
  have hS := (E.nonneg t₀ le_rfl).trans (E.bound _ le_rfl)
  obtain ⟨b,t,Q,_,_,hQ,ho⟩ := outer_estimate hν B hC₀ g.cost_pos
    (by positivity : 0 < E.B+2)
  have htest := Translation.tested hν hk hc hr hp hA hsize hβ hP hu
    h.power h.unit h.room hw (traceRadius_pos (-B)) (traceRadius_le _) (spanBound B)
  have hT := T.E.size
  have hden : 0 < 64*(T.E.c:ℝ) := by
    have hi : 0 < T.E.c := by omega
    positivity
  refine ⟨(R 0).totalCost T B g.cost D₀ K₀ G H Q,?_⟩
  filter_upwards [Ioo_mem_nhdsGT one_pos,
    Ioo_mem_nhdsGT (div_pos (traceRadius_pos (-B)) hden)] with b' hb hb'
  have hsmall : 64*(T.E.c:ℝ)*b' ≤ traceRadius (-B) := (le_div_iff₀' hden).mp hb'.2.le
  have hrad := tendsto_exp_neg_atTop_nhds_zero.comp hy
  have hL := tendsto_exp_atTop.comp hy
  refine Eventually.filter_mono hul ?_
  filter_upwards [hsp,size hz ht,hf.eventually_sample hO (E := E) rfl hz ht hv,
    hj.eventually hw₀,hj.eventually hf₀,hj.eventually htest,
    hj.eventually (Peak.Wall.trajectory_local hν hk D hp hA'),
    hj.eventually_ge_atTop (threshold 64 (-B)),hj.eventually_ge_atTop t,
    ht.eventually_ge_atTop (max τ (g.span/g.c)),
    hrad.eventually_le_const hb.1,hrad.eventually_le_const (div_pos (traceRadius_pos (-B))
      (by norm_num : (0:ℝ) < 4)),
    hL.eventually_ge_atTop (spanBound B + 32),hL.eventually_ge_atTop b,
    hv.eventually_le_const (half_pos T.E.test.gain),
    hv.eventually_le_const (by norm_num : (0:ℝ) < 1/2)]
    with i hi hsi hpi hwi hfi hti hui hti' hti'' hdi hbi hbi' hLi hLi' hri hri' s hs v hv'
  obtain ⟨h₁,h₂,h₃⟩ := hwi hi
  obtain ⟨n,J,hU,_⟩ := hui
  have hpr : Primitive (R i).ν (R i).V (exp (R i).t) (M i) g.c g.cost
      (z i).ν (a i) (R i).A := hpi
  have hch := chain_of_primitive (F := R i) T h₁.time hpr g.cost_pos.le (hz i).size_pos.le
    ⟨(hz i).1.1.le,(hz i).2.1⟩ hb.2.le h₁.room
    (by linarith only [hi.positive,hi.room]) hi.inner h₁.polar h₁.read
  have ht₀ := (max_le_iff.mp hdi).1.trans (min_le_left ..)
  obtain ⟨hl,hr⟩ := le_min_iff.mp (le_min_iff.mp (max_le_iff.mp hdi).2).2
  have hf' := hfi _ _ ht₀ (fun x hx => hO ((hz i).2.2.2.2 x hx)) hl
    (hr.trans (sub_le_sub_left (Nat.cast_le.mpr (Nat.le_succ _)) _))
    _ h₁.radius hi.inner ((w i).v ^ 2)
  have ho' := ho (F := R i) rfl hti'' hs hv' hLi' (T.E.test.small.trans
    (by norm_num : (1:ℝ)/8 ≤ 1/2)) (by linarith only [hi.positive,hi.room])
    ⟨(hz i).1.1.le,hri'⟩ hsi hU rfl h₂ h₃ hpr
  exact combine (F := R i) (U := U) pk g₀ hD₀ hc₀ hH.le hQ.le hti' hs hv'
    hi.positive hi.room (hi.report.trans (div_le_self (exp_pos _).le (by norm_num)))
    hLi ((le_div_iff₀' (by norm_num : (0:ℝ) < 4)).mp hbi')
    hch hbi hb.2.le hsmall hri hf' hU rfl (fun j => (h₁.read j).bounded) hti ho'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Visit
