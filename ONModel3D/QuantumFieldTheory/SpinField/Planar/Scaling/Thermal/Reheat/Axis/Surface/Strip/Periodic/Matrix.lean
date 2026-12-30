module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Periodic.Network
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Matrix
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Product
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Cycle.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Spectrum.Trace
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Spectrum.Ratio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The periodic matrix trace converges to the graph partition. Its normalized
trace is controlled by comparing a time interval to its double. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Periodic

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light.Slab
open Planar.Recovery.Plane.Pressure.Thermal.Matrix (Layer network Vertex)
open scoped ComplexOrder Topology Matrix.Norms.L2Operator

variable (β : Length.Band)
section
variable {X : Type*} [Fintype X]
/-- The normalized transfer uses the canonical left endpoints of the angle cells. -/
def transfer (n : ℕ) (f g : X → X) : Matrix (Layer X n) (Layer X n) ℂ :=
  Kernel.complexTransfer (β : ℝ) (Angular.canonical n) f g

theorem transfer_posSemidef (n : ℕ) (f g : X → X) : (transfer β n f g).PosSemidef :=
  Kernel.complexTransfer_posSemidef (Length.in_band β.property).1.le _ _ _

variable [DecidableEq X]

/-- The positive trace at the specified temporal period. -/
def Z (n : ℕ) (L : ℕ+) (f g : X → X) : ℝ :=
  ((transfer β n f g) ^ L.val).trace.re

theorem Z_nonneg (n : ℕ) (L : ℕ+) (f g : X → X) : 0 ≤ Z β n L f g :=
  Spectrum.trace_pow_nonneg (transfer_posSemidef β n f g) L.val

/-- Full bond product of a periodic spin word. -/
def bondWeight (L : ℕ+) (f g : X → X) (u : ZMod L.val → X → Spin 2) : ℝ :=
  ∏ t, ∏ x, Kernel.bond (β : ℝ) (u t x) (u t (f x)) *
    Kernel.bond (β : ℝ) (u t x) (u t (g x)) * Kernel.bond (β : ℝ) (u t x) (u (t+1) x)

omit [DecidableEq X] in
theorem bondWeight_pos (L : ℕ+) (f g : X → X) (u : ZMod L.val → X → Spin 2) :
    0 < bondWeight β L f g u := by
  refine Finset.prod_pos fun t _ => Finset.prod_pos fun x _ => ?_
  exact mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (Real.exp_pos _)

theorem trace_eq_average (n : ℕ) (L : ℕ+) (f g : X → X) :
    ((transfer β n f g) ^ L.val).trace =
      ↑((Fintype.card (ZMod L.val → Layer X n) : ℝ)⁻¹ *
        ∑ u : ZMod L.val → Layer X n, bondWeight β L f g (fun t x => Angular.canonical n (u t x))) := by
  exact Cycle.trace_transfer (β : ℝ) (Angular.canonical n) f g

theorem Z_eq_average (n : ℕ) (L : ℕ+) (f g : X → X) :
    Z β n L f g = (Fintype.card (ZMod L.val → Layer X n) : ℝ)⁻¹ *
      ∑ u : ZMod L.val → Layer X n, bondWeight β L f g (fun t x => Angular.canonical n (u t x)) :=
  (congrArg Complex.re (trace_eq_average β n L f g)).trans (Complex.ofReal_re _)

theorem trace_eq_Z (n : ℕ) (L : ℕ+) (f g : X → X) :
    ((transfer β n f g) ^ L.val).trace = (Z β n L f g : ℂ) := by
  rw [Z_eq_average]
  exact trace_eq_average β n L f g

theorem Z_pos (n : ℕ) (L : ℕ+) (f g : X → X) : 0 < Z β n L f g := by
  rw [Z_eq_average]
  have hc : 0 < (Fintype.card (ZMod L.val → Layer X n) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  exact mul_pos (inv_pos.mpr hc)
    (Finset.sum_pos (fun _ _ => bondWeight_pos β L f g _) Finset.univ_nonempty)

theorem transfer_norm_pos (n : ℕ) (f g : X → X) : 0 < ‖transfer β n f g‖ := by
  apply norm_pos_iff.mpr
  intro hz
  have h := Z_pos β n 1 f g
  simp only [Z,hz,PNat.val_ofNat,pow_one,Matrix.trace_zero,Complex.zero_re,lt_self_iff_false] at h

/-- Twice the transfer interval bounds the trace defect without a factor
depending on the size of the finite angle or layer space. -/
theorem log_bound (n : ℕ) (L : ℕ+) (f g : X → X) :
    0 ≤ Real.log (Z β n L f g / ‖transfer β n f g‖ ^ L.val) ∧
      Real.log (Z β n L f g / ‖transfer β n f g‖ ^ L.val) ≤
        2 * Real.log (Z β n L f g) - Real.log (Z β n (2*L) f g) := by
  have hZ := Z_pos β n L f g
  have hp := pow_pos (transfer_norm_pos β n f g) L.val
  have hlow : ‖transfer β n f g‖ ^ L.val ≤ Z β n L f g :=
    Spectrum.trace_pow_lower (transfer_posSemidef β n f g) L.pos
  refine ⟨Real.log_nonneg ((one_le_div hp).mpr hlow),?_⟩
  have hupper : Z β n (2*L) f g ≤ Z β n L f g * ‖transfer β n f g‖ ^ L.val := by
    simp only [Z,PNat.mul_coe,PNat.val_ofNat,two_mul]
    exact Spectrum.trace_pow_add_bound (transfer_posSemidef β n f g) L.val L.val
  have h := Real.log_le_log (Z_pos β n (2*L) f g) hupper
  rw [Real.log_mul hZ.ne' hp.ne'] at h
  rw [Real.log_div hZ.ne' hp.ne']
  linarith only [h]

end

variable {X : Type} [Fintype X] [DecidableEq X]

theorem weight_eq_bondWeight (L : ℕ+) (f g : X → X) (u : Vertex L X → Spin 2) :
    weight β (network L f g) Finset.univ (XY.points (Vertex L X) u) =
      bondWeight β L f g (fun t x => u (t,x)) := by
  classical
  rw [weight_sum, bondWeight]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
  change Real.exp (∑ t : ZMod L.val, ∑ x : X,
    ((β : ℝ) * XY.re (XY.point (u (t,x)) / XY.point (u (t+1,x))) +
      (β : ℝ) * XY.re (XY.point (u (t,x)) / XY.point (u (t,f x))) +
      (β : ℝ) * XY.re (XY.point (u (t,x)) / XY.point (u (t,g x))))) = _
  simp only [← XY.inner_eq, Kernel.bond, ← Real.exp_add, ← Real.exp_sum]
  apply congrArg Real.exp
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ => by ring

/-- The powered trace is the uniform sum of the mother-network weight
over the canonical angle grid. -/
theorem Z_eq_graph_average (n : ℕ) (L : ℕ+) (f g : X → X) :
    Z β n L f g = (Fintype.card (Vertex L X → Angular.Bits n) : ℝ)⁻¹ *
      ∑ u : Vertex L X → Angular.Bits n,
        weight β (network L f g) Finset.univ
          (XY.points (Vertex L X) (Angular.canonical n ∘ u)) := by
  let e := Equiv.curry (ZMod L.val) X (Angular.Bits n)
  rw [Z_eq_average,Fintype.card_congr e]
  congr 1
  symm
  exact Fintype.sum_equiv e _ _ fun u =>
    weight_eq_bondWeight β L f g (Angular.canonical n ∘ u)

/-- For a fixed period, angular depth goes to the Haar partition of the
original network. -/
theorem Z_tendsto (L : ℕ+) (f g : X → X) :
    Tendsto (fun n => Z β n L f g) atTop (𝓝 (partition β (network L f g) Finset.univ)) := by
  let V := Vertex L X
  let G := network L f g
  let W (η : V → Spin 2) : ℝ := weight β G Finset.univ (XY.points V η)
  have hc : Continuous W := (continuous_weight β G Finset.univ).comp (XY.points V).continuous
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have ht (η : V → Spin 2) :
      Tendsto (fun n => W (Angular.canonical n ∘ Angular.record n η)) atTop (𝓝 (W η)) :=
    (hc.tendsto η).comp (tendsto_pi_nhds.mpr fun x => Angular.canonical_tendsto (η x))
  have h := Angular.record_limit (T := V)
    (fun n u => W (Angular.canonical n ∘ u)) (f := W) (C := M)
    (fun _ _ => hM _ (Set.mem_univ _)) (.of_forall ht)
  have he := (XY.points_preserving V).integral_comp (XY.points V).measurableEmbedding
    (weight β G Finset.univ)
  change (∫ η, W η ∂spinProduct 2 V) = partition β G Finset.univ at he
  rw [he] at h
  refine h.congr fun n => ?_
  simp only [smul_eq_mul,W,G,V,Z_eq_graph_average]
  congr 1
  · exact congrArg (fun h : Fintype (Vertex L X → Angular.Bits n) =>
      ((@Fintype.card _ h : ℝ)⁻¹)) (Subsingleton.elim _ _)
  · exact congrArg (fun h : Fintype (Vertex L X → Angular.Bits n) =>
      ∑ u ∈ @Finset.univ _ h, weight β G Finset.univ (XY.points V (Angular.canonical n ∘ u)))
      (Subsingleton.elim _ _)

theorem budget (L : ℕ+) (f g : X → X) {P C δ ε : ℝ} (hε : 0 < ε)
    (hC : |value β (network L f g) Finset.univ - P| ≤ C)
    (hT : 2*value β (network L f g) Finset.univ - value β (network (2*L) f g) Finset.univ ≤ δ) :
    ∀ᶠ n in atTop,
      |Real.log (Z β n L f g) - P| ≤ C+ε ∧
      0 ≤ Real.log (Z β n L f g) - L.val * Real.log ‖transfer β n f g‖ ∧
      Real.log (Z β n L f g) - L.val * Real.log ‖transfer β n f g‖ ≤ δ+ε := by
  have hl (t : ℕ+) :
      Tendsto (fun n => Real.log (Z β n t f g)) atTop (𝓝 (value β (network t f g) Finset.univ)) :=
    (Real.continuousAt_log (partition_pos β (network t f g) Finset.univ).ne').tendsto.comp
      (Z_tendsto β t f g)
  have hc := ((hl L).sub_const P).abs.eventually_lt_const (hC.trans_lt (lt_add_of_pos_right C hε))
  have ht := (((hl L).const_mul 2).sub (hl (2*L))).eventually_lt_const
    (hT.trans_lt (lt_add_of_pos_right δ hε))
  filter_upwards [hc,ht] with n hnC hnT
  obtain ⟨ha,hb⟩ := log_bound β n L f g
  rw [Real.log_div (Z_pos β n L f g).ne' (pow_pos (transfer_norm_pos β n f g) _).ne',
    Real.log_pow] at ha hb
  exact ⟨hnC.le,ha,hb.trans hnT.le⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Periodic
end
