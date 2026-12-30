module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Slit.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Pull
import Mathlib.Tactic.Linarith

/-! Matching Gibbs matrix elements on dense sets of source preparations
suffices for arbitrary strongly realized input vectors in two frames. -/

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
open Cone (Realizes Member)
open Positive.Cross (Frame)

variable {ι : Type*} {l : Filter ι} {P : Fiber}
    {A B : Frame P l} {v w R S : ι → State} {x y : P.E}

def Compare (A B : Frame P l) (R S : ι → State) (x : P.E) : Prop :=
  ∃ v w, Realizes A v x ∧ Realizes B w x ∧
    Tendsto (fun i => ⟪w i,S i⟫_ℝ - ⟪v i,R i⟫_ℝ) l (𝓝 0)

def Limited (l : Filter ι) (R : ι → State) : Prop :=
  ∃ b ≥ (0:ℝ), ∀ᶠ i in l, ‖R i‖ ≤ b

theorem Compare.span {D : Set P.E} (h : ∀ x ∈ D, Compare A B R S x)
    (hx : x ∈ Submodule.span ℝ D) : Compare A B R S x := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero =>
    refine ⟨fun _ => 0,fun _ => 0,?_,?_,?_⟩ <;> simp [Realizes] <;> exact tendsto_const_nhds
  | add _ _ _ _ ih ik =>
    obtain ⟨v₁,w₁,hv₁,hw₁,ht₁⟩ := ih
    obtain ⟨v₂,w₂,hv₂,hw₂,ht₂⟩ := ik
    refine ⟨_,_,hv₁.add hv₂,hw₁.add hw₂,?_⟩
    have he := ht₁.add ht₂
    rw [add_zero] at he
    exact he.congr fun _ => by rw [inner_add_left,inner_add_left]; ring
  | smul c _ _ ih =>
    obtain ⟨v,w,hv,hw,ht⟩ := ih
    refine ⟨_,_,hv.scale c,hw.scale c,?_⟩
    have he := ht.const_mul c
    rw [mul_zero] at he
    exact he.congr fun i => (mul_sub ..).trans (congrArg₂ (· - ·)
      (real_inner_smul_left (w i) (S i) c).symm (real_inner_smul_left (v i) (R i) c).symm)

private theorem estimate {a b c d p q : State} :
    |⟪a,p⟫_ℝ - ⟪b,q⟫_ℝ| ≤ |⟪c,p⟫_ℝ - ⟪d,q⟫_ℝ| + dist a c*‖p‖ + dist b d*‖q‖ := by
  rw [dist_eq_norm,dist_eq_norm]
  have h₁ := abs_le.mp (abs_real_inner_le_norm (a-c) p)
  have h₂ := abs_le.mp (abs_real_inner_le_norm (b-d) q)
  rw [inner_sub_left] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,
    le_abs_self (⟪c,p⟫_ℝ - ⟪d,q⟫_ℝ),neg_le_abs (⟪c,p⟫_ℝ - ⟪d,q⟫_ℝ)]

theorem Compare.dense (hR : Limited l R) (hS : Limited l S)
    {D : Set P.E} (h : ∀ x ∈ D, Compare A B R S x)
    (hx : x ∈ (Submodule.span ℝ D).topologicalClosure)
    (hv : Realizes A v x) (hw : Realizes B w x) :
    Tendsto (fun i => ⟪w i,S i⟫_ℝ - ⟪v i,R i⟫_ℝ) l (𝓝 0) := by
  obtain ⟨b,hb,hb'⟩ := hR
  obtain ⟨c,hc,hc'⟩ := hS
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp hx
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hs := ((tendsto_const_nhds (x := x)).dist ht)
  have hl := (hs.mul_const c).add (hs.mul_const b)
  rw [dist_self,zero_mul,zero_mul,zero_add] at hl
  obtain ⟨n,hn⟩ := (hl.eventually_lt_const hε).exists
  obtain ⟨u,z,hu,hz,he⟩ := Compare.span h (hf n)
  have hm := (he.abs.add ((distance hw hz).mul_const c)).add ((distance hv hu).mul_const b)
  rw [abs_zero,zero_add] at hm
  filter_upwards [hb',hc',hm.eventually_lt_const hn] with i h₁ h₂ hi
  rw [Real.dist_eq,sub_zero]
  refine (estimate (c := z i) (d := u i)).trans_lt (lt_of_le_of_lt ?_ hi)
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂ dist_nonneg))
    (mul_le_mul_of_nonneg_left h₁ dist_nonneg)

theorem realizes_comp {κ : Type*} {m : Filter κ} {k : κ → ι} (hk : Tendsto k m l)
    (hv : Realizes A v x) : Realizes (Mixing.pull A hk) (v ∘ k) x := Tendsto.comp hv hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Slit
end
