module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Pressure.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Flat.Layer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Cycle.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Spectrum.Trace
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Spectrum.Ratio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Finite angular transfer on a rectangular torus. Its pressure allowance is
chosen before fixing a temperature in the band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Flat

open Filter StatisticalMechanics PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light.Slab
open Light.Slab.Flat (bonds full full_pos full_cube density density_mono log_lower)
open scoped ComplexOrder Topology Matrix.Norms.L2Operator

export Equator.Loop.Time.Light.Slab.Flat (Layer Section)

variable (β : Length.Band)

/-- The canonical spin truncation respects exact replacement of any
finite set of recorded bits. -/
def layer (n : ℕ) (b d : ℕ+) : Matrix (Layer n b d) (Layer n b d) ℂ :=
  Kernel.complexTransfer (β : ℝ) (Angular.canonical n) (· + (1,0)) (· + (0,1))

def Z (n : ℕ) (L b d : ℕ+) : ℝ :=
  Light.Slab.Torus.partitionWith Angular.canonical (β : ℝ) (Cylinder.High.box L b d) n

section

variable (n : ℕ) (L b d : ℕ+)

theorem layer_pos : (layer β n b d).PosSemidef :=
  Kernel.complexTransfer_posSemidef (Length.in_band β.property).1.le _ _ _

theorem Z_pos : 0 < Z β n L b d := Light.Slab.Torus.partitionWith_pos _ _ _ _

theorem Z_tendsto : Tendsto (fun n => Z β n L b d) atTop (𝓝 (full (β : ℝ) L b d)) :=
  Light.Slab.Torus.partitionWith_tendsto _ _ _ Angular.canonical_tendsto

theorem trace_layer : Matrix.trace (layer β n b d ^ L.val) = Z β n L b d := by
  let e := Equiv.curry (ZMod L.val) (Section b d) (Angular.Bits n)
  rw [layer,Kernel.complexTransfer,Cycle.trace_transfer,Z,Light.Slab.Torus.partitionWith,
    Fintype.card_congr e]
  apply congrArg Complex.ofReal
  congr 1
  symm
  exact Fintype.sum_equiv e _ _ fun u => bonds (β : ℝ) L b d (Angular.canonical n ∘ u)

theorem trace_re : (layer β n b d ^ L.val).trace.re = Z β n L b d := by
  rw [trace_layer,Complex.ofReal_re]

theorem layer_pow_le : ‖layer β n b d‖ ^ L.val ≤ Z β n L b d := by
  rw [← trace_re]
  exact Spectrum.trace_pow_lower (layer_pos β n b d) L.pos

theorem layer_norm_pos : 0 < ‖layer β n b d‖ := by
  apply norm_pos_iff.mpr
  intro hz
  have h := trace_re β n 1 b d
  rw [hz,zero_pow (show (1:ℕ+).val ≠ 0 by decide),Matrix.trace_zero,Complex.zero_re] at h
  exact (Z_pos β n 1 b d).ne h

theorem Z_ratio (k : ℕ) :
    Z β n ⟨L.val+k, Nat.add_pos_left L.pos k⟩ b d ≤ Z β n L b d * ‖layer β n b d‖^k := by
  let R : ℕ+ := ⟨L.val+k, Nat.add_pos_left L.pos k⟩
  change Z β n R b d ≤ _
  rw [← trace_re,← trace_re]
  exact Spectrum.trace_pow_add_bound (layer_pos β n b d) _ _

end

def pressure : ℝ := Cylinder.Excess.bulk 2 (β : ℝ)

def area (b d : ℕ+) : ℝ := (b.val:ℝ) * d.val * pressure β

variable (L b d : ℕ+)

theorem volume : (L.val:ℝ) * area β b d ≤ Real.log (full (β : ℝ) L b d) := by
  rw [area,pressure,← mul_assoc,← mul_assoc]
  exact log_lower (Length.in_band β.property).1.le (Strip.Pressure.input β) L b d

theorem log_Z_tendsto :
    Tendsto (fun n => Real.log (Z β n L b d)) atTop (𝓝 (Real.log (full (β : ℝ) L b d))) :=
  (Z_tendsto β L b d).log (full_pos (β : ℝ) L b d).ne'

/-- First enlarge the time period at a fixed finite cross section.
This avoids any dimensional loss when the angular alphabet is refined. -/
theorem log_norm_lower {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, area β b d - δ ≤ Real.log ‖layer β n b d‖ := by
  obtain ⟨k,hk⟩ := exists_nat_gt
    (max 0 ((Real.log (full (β : ℝ) 1 b d) - area β b d + 2) / δ))
  obtain ⟨hk₀,hk₁⟩ := max_lt_iff.mp hk
  rw [div_lt_iff₀ hδ] at hk₁
  let R : ℕ+ := ⟨1+k,by omega⟩
  have hR := volume β R b d
  rw [show (R.val:ℝ) = 1+(k:ℝ) by simp [R]] at hR
  filter_upwards [(log_Z_tendsto β 1 b d).eventually
      (ge_mem_nhds (lt_add_one (Real.log (full (β : ℝ) 1 b d)))),
    (log_Z_tendsto β R b d).eventually
      (le_mem_nhds (sub_one_lt (Real.log (full (β : ℝ) R b d))))] with n h₁ h₂
  have h := Real.log_le_log (Z_pos β n R b d) (Z_ratio β n 1 b d k)
  rw [Real.log_mul (Z_pos β n 1 b d).ne' (pow_pos (layer_norm_pos β n b d) _).ne',
    Real.log_pow] at h
  apply le_of_mul_le_mul_left _ hk₀
  linarith only [h,hR,h₁,h₂,hk₁]

theorem log_norm_bound (n : ℕ) :
    (L.val:ℝ) * Real.log ‖layer β n b d‖ ≤ Real.log (Z β n L b d) := by
  have h := Real.log_le_log (pow_pos (layer_norm_pos β n b d) _) (layer_pow_le β n L b d)
  rwa [Real.log_pow] at h

/-- The pressure error is uniform before fixing the temperature and the box. -/
theorem log_upper {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C) :
    ∀ᶠ R in Cylinder.Shape.widths, ∀ (β : Length.Band) (L b d : ℕ+), R ≤ L → R ≤ b → R ≤ d →
      L.val ≤ C*R.val → b.val ≤ C*R.val → d.val ≤ C*R.val →
      Real.log (full β L b d) ≤ (L.val:ℝ)*b.val*d.val*pressure β + ε*R.val := by
  filter_upwards [Cylinder.Shape.even,Strip.Pressure.uniform (show 0 < ε/C^3 by positivity)]
    with R he hr β L b d hL hb hd h₁ h₂ h₃
  have hR : (0:ℝ) < R.val := by exact_mod_cast R.pos
  have hl := L.pos
  have hb' := b.pos
  have hd' := d.pos
  have hβ := (Length.in_band β.property).1.le
  have hupper : density β R R R ≤ pressure β + (ε/C^3)/(R.val:ℝ)^2 := by
    rw [density,full_cube hβ R he,← pow_two,← pow_succ]
    exact hr β
  have ht := (density_mono hβ hL hb hd).trans hupper
  rw [density, div_le_iff₀ (by positivity), add_mul, mul_comm (pressure β)] at ht
  refine ht.trans (add_le_add le_rfl ?_)
  have hv : (L.val:ℝ)*b.val*d.val ≤ C*R.val * (C*R.val) * (C*R.val) := by gcongr
  exact (mul_le_mul_of_nonneg_left hv (by positivity :
    0 ≤ ε/C^3/(R.val:ℝ)^2)).trans_eq (by field_simp)

/-- The ordinary periodic volume and the leading eigenvalue are both
controlled on the same finite angular grid. -/
theorem bounds {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C) :
    ∀ᶠ R in Cylinder.Shape.widths, ∀ (β : Length.Band) (L b d : ℕ+), R ≤ L → R ≤ b → R ≤ d →
      L.val ≤ C*R.val → b.val ≤ C*R.val → d.val ≤ C*R.val →
      ∀ᶠ n in atTop,
        (L.val:ℝ)*area β b d - ε*R.val ≤ (L.val:ℝ)*Real.log ‖layer β n b d‖ ∧
        (L.val:ℝ)*Real.log ‖layer β n b d‖ ≤ Real.log (Z β n L b d) ∧
        Real.log (Z β n L b d) ≤ (L.val:ℝ)*area β b d + ε*R.val := by
  filter_upwards [log_upper (half_pos hε) hC] with
    R hR β L b d hL hb hd h₁ h₂ h₃
  have hp : (0:ℝ) < L.val := by exact_mod_cast L.pos
  have hr : (0:ℝ) < R.val := by exact_mod_cast R.pos
  have hz : Real.log (full (β : ℝ) L b d) < L.val * area β b d + ε*R.val := by
    refine lt_of_le_of_lt (hR β L b d hL hb hd h₁ h₂ h₃) ?_
    rw [area, pressure, ← mul_assoc (L.val:ℝ) _ (Cylinder.Excess.bulk 2 (β : ℝ)),
      ← mul_assoc (L.val:ℝ) _ (d.val:ℝ)]
    gcongr
    exact half_lt_self hε
  filter_upwards [log_norm_lower β b d (show 0 < ε*R.val/L.val by positivity),
    (log_Z_tendsto β L b d).eventually (ge_mem_nhds hz)] with n hn hn'
  refine ⟨?_,log_norm_bound β L b d n,hn'⟩
  have hs := mul_le_mul_of_nonneg_left hn hp.le
  rw [mul_sub,mul_div_cancel₀ _ hp.ne'] at hs
  exact hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Flat
end
