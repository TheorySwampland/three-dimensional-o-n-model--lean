module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Pair

/-! # The lattice two-point reading at real observation times

Each insertion carries four powers of the reciprocal spacing.
Time is real and only the location of the reflecting plane is rounded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open Peak.Wall (Table Template terminal initial)
open Selection Selection.Observation.Estimate
open Discrete (Raw signal vector)
open Speed (spacing)
open MeasureTheory
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open scoped Topology

variable {ν : Mesh.Grid.Law} {α κ ξ t₀ K : ℝ}
    {V : ℝ → Raw} {T : Template (signal V)}

def raw (ν : Mesh.Grid.Law) (V : ℝ → Raw) (j : Fin 3) (t : ℝ) :=
  Real.exp t ^ 8 * ∫ σ, Displacement.divergence (V t) j σ *
    Displacement.divergence (V t) j (σ ∘ axisReflection 2 (2 * terminal t)) ∂ν.toMeasure

theorem raw_eq (hν : IsFreeBoundaryState betaChi ν) (_h : Table V T α κ ξ t₀ K)
    (j : Fin 3) (hj : ∀ s, T.X s = vector (spacing s) (V s) j) :
    ∀ᶠ t in atTop, raw ν V j t = Shell.mirror ν (T.X t) (terminal t)^2 := by
  filter_upwards [T.bounded,T.localize _ one_pos] with t hb hl
  rw [initial,one_mul,Nat.floor_natCast] at hl
  have hw := Displacement.inBox_bounded ν hb hl
  rw [raw,Shell.mirror_sq hν hw.measurable hw.memLp hl le_rfl,hj]
  simp only [vector,spacing,Real.exp_neg,inv_inv,Pi.smul_apply,smul_eq_mul]
  simp_rw [mul_mul_mul_comm (Real.exp t^4) _ (Real.exp t^4) _,← sq,← pow_mul]
  rw [integral_const_mul]
  rfl

theorem raw_zero (hν : IsFreeBoundaryState betaChi ν) (h : Table V T α κ ξ t₀ K)
    (j : Fin 3) (hj : ∀ s, T.X s = vector (spacing s) (V s) j)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (hz : Tendsto (raw ν V j ∘ t) atTop (𝓝 0)) :
    Tendsto (fun i => signal V (t i)) atTop (𝓝 0) := by
  apply terminal_zero hν h ht
  have hd := hz.sqrt
  rw [Real.sqrt_zero] at hd
  refine hd.congr' ?_
  filter_upwards [ht.eventually (raw_eq hν h j hj)] with i hi
  rw [Function.comp_apply,hi,Real.sqrt_sq (Shell.mirror_nonneg ..)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
end
