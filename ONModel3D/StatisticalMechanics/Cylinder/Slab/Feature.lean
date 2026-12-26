module

public import ONModel3D.StatisticalMechanics.Cylinder.Slab.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Extension.Kernel
import Mathlib.Tactic

/-! The one-step kernel on the two end layers is an exponential Gram
kernel with real weights at its two arguments. The vacuum wave factors
are included in the weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Slab

open Filter MeasureTheory Stationary
open FixedCenter.Large
open scoped Topology ComplexConjugate InnerProductSpace

variable {N L : ℕ+} {β : ℝ} {m n k d a u : ℕ}

abbrev Index (N L : ℕ+) := Square L × Fin N

def neutral (N : ℕ+) : Charge.Turn N := ⟨0, by simp, by simp⟩

def atom (N L : ℕ+) (β : ℝ) : Index N L → C(Layer N L, ℂ) :=
  Charge.wave β (fun _ => neutral N) fun _ => ((0:ℝ):ℂ)

def core (N L : ℕ+) (β : ℝ) :=
  Charge.expKernel (Charge.gram (atom N L β) (atom N L β))

def side (N L : ℕ+) (β : ℝ) : C(Layer N L, ℝ) :=
  ⟨fun x => Real.exp (β * horizontal x / 2) / wave N L β x,
    ((continuous_const.mul Vacuum.continuous_horizontal).div_const _).rexp.div
      (wave N L β).continuous (fun x => (wave_pos β x).ne')⟩

theorem P_one (hβ : 0 ≤ β) (x y : Layer N L) :
    (P N L β 1 x y : ℂ) =
      (side N L β x : ℂ) * core N L β (x,y) * side N L β y / Vacuum.lead N L β := by
  have he : Charge.transfer (Extension.potential N L β) (core N L β) = Vacuum.K N L β := by
    unfold core atom
    rw [Charge.gram_wave_real hβ]
    exact Extension.twisted_zero N L β (neutral N)
  have hk := congrArg (fun K : C(Layer N L × Layer N L, ℂ) => K (x,y)) he
  change (Real.exp (β * horizontal x / 2) : ℂ) * core N L β (x,y) *
    (Real.exp (β * horizontal y / 2) : ℂ) = Spectral.power N L β 1 (x,y) at hk
  rw [P, Complex.ofReal_div, power_real, ← hk]
  simp only [side, ContinuousMap.coe_mk, Complex.ofReal_div, Complex.ofReal_mul, pow_one]
  simp only [div_eq_mul_inv,mul_inv]
  ring

def feature (N L : ℕ+) (β : ℝ) (m : ℕ) : Index N L ⊕ Index N L → C(Path N L m, ℂ)
  | .inl i => (atom N L β i).comp ⟨fun s => s 0, continuous_apply _⟩
  | .inr i => (atom N L β i).comp ⟨fun s => s (Fin.last m), continuous_apply _⟩

def factor (N L : ℕ+) (β : ℝ) (m : ℕ) : C(Path N L m, ℂ) :=
  ⟨fun s => ((side N L β (s 0) * side N L β (s (Fin.last m)) / Vacuum.lead N L β : ℝ) : ℂ),
    by fun_prop⟩

theorem feature_product (β : ℝ) (s t : Path N L m) :
    Charge.expKernel (Charge.gram (feature N L β m) (feature N L β m)) (s,t) =
      core N L β (s 0, t 0) * core N L β (s (Fin.last m), t (Fin.last m)) := by
  rw [Charge.expKernel, Charge.gram, ContinuousMap.coe_mk, ContinuousMap.coe_mk,
    Fintype.sum_sum_type, Complex.exp_add]
  rfl

theorem dress_link (hβ : 0 ≤ β) (N L : ℕ+) (m : ℕ) :
    link N L β m 1 = Charge.dress (factor N L β m) (factor N L β m)
      (Charge.expKernel (Charge.gram (feature N L β m) (feature N L β m))) := by
  refine ContinuousMap.ext fun ⟨s,t⟩ => ?_
  change (join β 1 s t : ℂ) = factor N L β m s *
    Charge.expKernel (Charge.gram (feature N L β m) (feature N L β m)) (s,t) * factor N L β m t
  rw [feature_product, join, Complex.ofReal_mul, P_one hβ, P_one hβ]
  simp only [factor, ContinuousMap.coe_mk, Complex.ofReal_div, Complex.ofReal_mul]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Slab
end
