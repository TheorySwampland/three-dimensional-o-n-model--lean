module

public import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.Limit
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Gap
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean

/-! Ward normalization of the infinite-volume susceptibility. The domination of
longitudinal fluctuations by one transverse component gives a sphere sum rule
that rules out zero mass at all field strengths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Kernel

open Filter MeasureTheory PhaseDiagram FixedCenter.Large
open PhaseDiagram.Threshold (Side Cube project)
open Stiffness.Slab (fieldKernel torusKernel)
open ExternalField (selectedState selectedState_spec)
open QuantumFieldTheory.SpinField.Critical.Activation (fieldState)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β h : ℝ}

section Periodic

variable {A : Type} [AddCommGroup A] [Fintype A]

theorem tilt_eq_act (β h : ℝ) (i : Fin N) (p : Site →+ A) :
    Response.tilt β p i h =
      Stiffness.Slab.act i Prod.fst (FixedCenter.Large.target p) (fun _ => β) (fun _ => h) := by
  funext σ
  rw [Response.tilt, Stiffness.Slab.act, Response.exchange_eq]
  simp only [LeeYang.projection, QuantumFieldTheory.SpinField.Critical.Activation.total,
    Finset.mul_sum]

theorem torus_eq_pair (p : Site →+ A) (z : A) :
    torusKernel i j β h p z = Response.pair β p i j h z := by
  rw [Response.pair, tilt_eq_act]
  rfl

theorem torus_ward (hij : i ≠ j) (hh : 0 < h) (p : Site →+ A) :
    magnetization (fieldState β p i h) i = h * ∑ z, torusKernel i j β h p z := by
  simp only [torus_eq_pair, Response.sum_pair β p hij.symm hh, Response.level]
  rw [mul_div_cancel₀ _ hh.ne']

theorem torus_diagonal (hij : i ≠ j) (hβ : 0 ≤ β) (h : ℝ) (p : Site →+ A) :
    1 ≤ (N : ℝ) * torusKernel i j β h p 0 + (magnetization (fieldState β p i h) i) ^ 2 := by
  classical
  have hc := ExternalField.Decay.covariance_le_pair
    (u := Prod.fst) (v := FixedCenter.Large.target p) (J := fun _ => β)
    (w := Stiffness.Slab.profile i (fun _ => h)) (A := 0) (fun _ => hβ)
    (Stiffness.Slab.profile_free hij) (fun _ _ => le_rfl) (fun _ => rfl)
    hij.symm hij.symm 0 0
  rw [← Stiffness.Slab.kernel_eq, ← Stiffness.Slab.act_eq, ← tilt_eq_act,
    LeeYang.covariance, Response.mean_level] at hc
  have hg := Response.gap_eq (β := β) (h := h) p hij.symm
  rw [Response.gap, LayerBridge.Capacity.mean_sub _
    (F := fun σ : A → Spin N => (σ 0).val i ^ 2) (G := fun σ => (σ 0).val j ^ 2)
    ((Response.continuous_spin_coord 0 i).pow 2)
    ((Response.continuous_spin_coord 0 j).pow 2) (Response.continuous_tilt β p i h)] at hg
  simp only [sq] at hg
  change 1 ≤ (N : ℝ) * torusKernel i j β h p 0 + Response.level β p i h ^ 2
  change |LeeYang.mean (Response.tilt β p i h) (fun σ => (σ 0).val i * (σ 0).val i) -
    Response.level β p i h * Response.level β p i h| ≤ torusKernel i j β h p 0 at hc
  rw [torus_eq_pair, Response.pair] at hc ⊢
  linarith only [hg, (abs_le.mp hc).2]

end Periodic

theorem tendsto_magnetization (hN : 2 ≤ N.val) (hβ : 0 < β) (hh : 0 < h) (k : Fin N) :
    Tendsto (fun L : Side => magnetization (fieldState β (project L) i h) k)
      atTop (𝓝 (magnetization (selectedState N β (ExternalField.unit i) h) k)) :=
  ((EuclideanSpace.proj k).continuous.tendsto _).comp
    (((continuous_magnetization N).tendsto _).comp (tendsto_cube hN hβ hh))

theorem transverse_zero (hN : 2 ≤ N.val) (hij : i ≠ j) (hβ : 0 < β) (hh : 0 < h) :
    magnetization (selectedState N β (ExternalField.unit i) h) j = 0 := by
  refine tendsto_nhds_unique (tendsto_magnetization (i := i) hN hβ hh j)
    (tendsto_const_nhds.congr fun L => ?_)
  have hc := Response.continuous_spin_coord (0 : Site) j
  rw [magnetization_apply, fieldState, integral_periodLaw _ _ hc, Response.integral_fieldLaw_eq_mean]
  simpa only [extendPeriod, map_zero] using
    (Response.mean_transverse β (project L) hij.symm hh 0).symm

theorem ward (hN : 2 ≤ N.val) (hij : i ≠ j) (hβ : 0 < β) (hh : 0 < h) :
    magnetization (selectedState N β (ExternalField.unit i) h) i =
      h * ∑' x, fieldKernel β i j h x :=
  tendsto_nhds_unique (tendsto_magnetization (i := i) hN hβ hh i)
    (((tendsto_sum hN hij hβ hh).const_mul h).congr fun L => (torus_ward hij hh (project L)).symm)

theorem diagonal (hN : 2 ≤ N.val) (hij : i ≠ j) (hβ : 0 < β) (hh : 0 < h) :
    1 ≤ (N : ℝ) * fieldKernel β i j h 0 + (h * ∑' x, fieldKernel β i j h x) ^ 2 := by
  rw [← ward hN hij hβ hh]
  have ht := tendsto_torus (i := i) (j := j) hN hβ hh 0
  simp only [map_zero] at ht
  exact ge_of_tendsto' ((ht.const_mul (N : ℝ)).add
    ((tendsto_magnetization (i := i) hN hβ hh i).pow 2))
    fun L => torus_diagonal hij hβ.le h (project L)

theorem mass_le (hN : 2 ≤ N.val) (hij : i ≠ j) (hβ : 0 < β) (hh : 0 < h) :
    ∑' x, fieldKernel β i j h x ≤ 1 / h := by
  rw [le_div_iff₀' hh, ← ward hN hij hβ hh]
  exact le_of_tendsto' (tendsto_magnetization (i := i) hN hβ hh i)
    fun L => Response.level_le_one (project L) β i h

theorem mass_pos (hN : 2 ≤ N.val) (hij : i ≠ j) (hβ : 0 < β) (hh : 0 < h) :
    0 < ∑' x, fieldKernel β i j h x := by
  have h0 := nonneg hN hij hβ hh
  refine (tsum_nonneg h0).lt_of_ne fun he => ?_
  have ht := (summable hN hij hβ hh).le_tsum 0 fun x _ => h0 x
  have h1 := diagonal hN hij hβ hh
  rw [← he, le_antisymm (ht.trans_eq he.symm) (h0 0)] at h1
  norm_num at h1

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Kernel
end
