module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence.Shell
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Packing

/-! Once the box of radius `K * R` has been included, every additional
bond has both endpoints on the same outer wire. The corresponding
constant cancels between numerator and partition function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Lattice

open MeasureTheory StatisticalMechanics PhaseDiagram NonGaussian
open NonGaussian.Threshold (betaChi_pos)
open XY.Current (internalBonds)
open Endpoint (Vertex root harmonic)

variable {K R : ℕ} {Λ : Finset Site} {b : ℝ}

/-- The two-root Fourier reading in the smallest enclosing box. -/
def wired (K R : ℕ) (b : ℝ) (j : ℕ) : ℝ :=
  let Λ := box (K * R)
  let g := identify (Bridge.freeGraph betaChi_pos.le Λ) (fun x => root K R x.val)
  XY.fourier g.charge (fun e => coupling K R b e.val)
    ((XY.evaluation (none : Vertex K R) / XY.evaluation (some none)) ^ j)

theorem wired_eq (K R : ℕ) (hb : 0 ≤ b) (j : ℕ) :
    wired K R b j = harmonic (graph (box (K * R)) K R hb) K R j := rfl

theorem wired_bound (K R : ℕ) (hb : 0 ≤ b) :
    wired K R b 1 ∈ Set.Icc 0 1 ∧ wired K R b 4 ∈ Set.Icc 0 (wired K R b 1 ^ 4) :=
  Endpoint.harmonic_bound (graph (box (K * R)) K R hb) K R

private theorem outer (hK : 2 ≤ K) (hR : 1 ≤ R) {x : Site}
    (hx : x ∉ box (K * R - 1)) : root K R x = some none := by
  have hs : (K : ℝ) * R ≤ ‖x‖ := by
    rw [← Nat.cast_mul]
    have h := Residence.radius_gt_of_notMem hx
    exact le_trans (Nat.cast_le.mpr (by omega)) (Residence.radius_le_norm x)
  have hr : (R : ℝ) < (K : ℝ) * R :=
    lt_mul_of_one_lt_left (Nat.cast_pos.mpr hR)
      (by exact_mod_cast (show 1 < K by omega))
  rw [root, ite_eq_right (hr.trans_le hs).not_ge, dite_eq_right hs.not_gt]

private theorem outer_bond (hK : 2 ≤ K) (hR : 1 ≤ R) (e : LatticeBond)
    (he : e ∉ internalBonds (box (K * R))) :
    root K R e.1 = root K R (target e) := by
  have hi : e ∉ incidentBonds (box (K * R - 1)) := by
    intro h
    have h' := XY.Current.Packing.incident_box (K * R - 1) h
    rw [Nat.sub_add_cancel (show 1 ≤ K * R by exact Nat.mul_pos (by omega) hR)] at h'
    exact he h'
  obtain ⟨hx, hy⟩ := not_or.mp (mt mem_incident.mpr hi)
  rw [outer hK hR hx, outer hK hR hy]

private theorem outer_factor (hK : 2 ≤ K) (hR : 1 ≤ R) (hΛ : box (K * R) ⊆ Λ)
    (b : ℝ) (θ : Vertex K R → Circle) :
    energy Λ K R b (θ ∘ root K R) =
      (∑ e ∈ internalBonds Λ \ internalBonds (box (K * R)), coupling K R b e) +
        energy (box (K * R)) K R b (θ ∘ root K R) := by
  rw [energy, energy, ← Finset.sum_sdiff (XY.Current.internal_mono hΛ)]
  refine congrArg (· + _) <| Finset.sum_congr rfl fun e he => ?_
  rw [Function.comp_apply, Function.comp_apply, outer_bond hK hR e (Finset.mem_sdiff.mp he).2,
    div_self', XY.re, Circle.coe_one, Complex.one_re, mul_one]

private theorem harmonic_ratio (Λ : Finset Site) (K R : ℕ) (hb : 0 ≤ b) (j : ℕ) :
    harmonic (graph Λ K R hb) K R j =
      (∫ θ, XY.re ((θ none / θ (some none)) ^ j) *
        Real.exp (energy Λ K R b (θ ∘ root K R)) ∂XY.product (Vertex K R)) /
      (∫ θ, Real.exp (energy Λ K R b (θ ∘ root K R)) ∂XY.product (Vertex K R)) := by
  let g := graph Λ K R hb
  have hw (θ : Vertex K R → Circle) :
      XY.angleWeight (identify g (fun x => root K R x.val)).charge g.coupling 1 θ =
        Real.exp (energy Λ K R b (θ ∘ root K R)) :=
    angle_energy (Λ := Λ) K R hb (θ ∘ root K R)
  change harmonic g K R j = _
  simp only [Endpoint.harmonic, XY.fourier, XY.coefficient, XY.partition, hw, ContinuousMonoidHom.pow_apply]
  rfl

/-- Wiring the full exterior removes every dependence on the size and
shape of the enclosing volume, for every harmonic separately. -/
theorem harmonic_eq_wired (hK : 2 ≤ K) (hR : 1 ≤ R) (hΛ : box (K * R) ⊆ Λ)
    (hb : 0 ≤ b) (j : ℕ) :
    harmonic (graph Λ K R hb) K R j = wired K R b j := by
  rw [harmonic_ratio, wired_eq K R hb, harmonic_ratio]
  simp_rw [outer_factor hK hR hΛ, Real.exp_add,
    mul_left_comm (XY.re _) (Real.exp (∑ e ∈ internalBonds Λ \ internalBonds (box (K * R)),
      coupling K R b e))]
  rw [integral_const_mul, integral_const_mul, mul_div_mul_left _ _ (Real.exp_pos _).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Lattice
