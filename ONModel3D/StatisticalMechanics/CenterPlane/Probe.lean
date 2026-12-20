module

public import ONModel3D.StatisticalMechanics.BondTransform
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Exponential tests and their moments in center-plane/short.md, lines 34–42.
A continuous linear functional on the sphere includes the difference of
any two finite conditional measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {x : Spin N} {L : C(Spin N,ℝ) →L[ℝ] ℝ}

def probe (w : SpinSpace N) : C(Spin N,ℝ) :=
  ⟨fun y => ⟪w,y.val⟫_ℝ, continuous_const.inner continuous_subtypeVal⟩

theorem probe_apply (w : SpinSpace N) (y : Spin N) : probe w y = ⟪w,y.val⟫_ℝ := rfl

theorem continuous_probe (N : ℕ+) : Continuous (probe (N := N)) :=
  (ContinuousMap.curry (⟨fun z : SpinSpace N × Spin N => ⟪z.1,z.2.val⟫_ℝ,
    continuous_fst.inner (continuous_subtypeVal.comp continuous_snd)⟩ : C(_,ℝ))).continuous

theorem probe_add (u v : SpinSpace N) : probe (u+v) = probe u + probe v := by
  ext y
  simp only [probe_apply, inner_add_left, ContinuousMap.add_apply]

theorem probe_smul (r : ℝ) (u : SpinSpace N) : probe (r • u) = r • probe u := by
  ext y
  simp only [probe_apply, real_inner_smul_left, ContinuousMap.smul_apply, smul_eq_mul]

def kernel (β : ℝ) (x : Spin N) (w : SpinSpace N) : C(Spin N,ℝ) :=
  ⟨fun y => Real.exp (β * ⟪w-x.val,y.val⟫_ℝ),
    (continuous_const.mul (continuous_const.inner continuous_subtypeVal)).rexp⟩

theorem kernel_apply (β : ℝ) (x : Spin N) (w : SpinSpace N) (y : Spin N) :
    kernel β x w y = Real.exp (β * ⟪w-x.val,y.val⟫_ℝ) := rfl

theorem continuous_kernel (β : ℝ) (x : Spin N) : Continuous (kernel β x) :=
  (ContinuousMap.curry (⟨fun z : SpinSpace N × Spin N => Real.exp (β * ⟪z.1-x.val,z.2.val⟫_ℝ),
    (continuous_const.mul ((continuous_fst.sub continuous_const).inner
      (continuous_subtypeVal.comp continuous_snd))).rexp⟩ : C(_,ℝ))).continuous

theorem kernel_self (β : ℝ) (x : Spin N) : kernel β x x.val = 1 := by
  ext
  simp [kernel_apply]

theorem kernel_offset (β : ℝ) (x : Spin N) (w u : SpinSpace N) (t : ℝ) :
    kernel β x (w + t • u) = kernel β x w * NormedSpace.exp (t • (β • probe u)) := by
  ext y
  have he := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℝ ℝ y)
    (ContinuousMap.evalCLM ℝ (M := ℝ) y).continuous (t • (β • probe u))
  change NormedSpace.exp (t • (β • probe u)) y = NormedSpace.exp ((t • (β • probe u)) y) at he
  rw [ContinuousMap.mul_apply, he, ← Real.exp_eq_exp_ℝ, kernel_apply, kernel_apply, ← Real.exp_add]
  simp only [ContinuousMap.smul_apply, smul_eq_mul, probe_apply, inner_sub_left, inner_add_left,
    real_inner_smul_left]
  congr 1
  ring

def moment (L : C(Spin N,ℝ) →L[ℝ] ℝ) (k : ℕ) (u : SpinSpace N) : ℝ := L (probe u ^ k)

theorem continuous_moment (L : C(Spin N,ℝ) →L[ℝ] ℝ) (k : ℕ) : Continuous (moment L k) :=
  L.continuous.comp ((continuous_probe N).pow k)

theorem moment_smul (L : C(Spin N,ℝ) →L[ℝ] ℝ) (k : ℕ) (r : ℝ) (u : SpinSpace N) :
    moment L k (r • u) = r^k * moment L k u := by
  rw [moment,probe_smul,smul_pow,map_smul,smul_eq_mul,moment]

def gap (L : C(Spin N,ℝ) →L[ℝ] ℝ) (β : ℝ) (x : Spin N) (w : SpinSpace N) : ℝ :=
  L (kernel β x w)

theorem continuous_gap (L : C(Spin N,ℝ) →L[ℝ] ℝ) (β : ℝ) (x : Spin N) :
    Continuous (gap L β x) := L.continuous.comp (continuous_kernel β x)

theorem gap_self (L : C(Spin N,ℝ) →L[ℝ] ℝ) (β : ℝ) (x : Spin N) :
    gap L β x x.val = L 1 := by rw [gap,kernel_self]

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
end
