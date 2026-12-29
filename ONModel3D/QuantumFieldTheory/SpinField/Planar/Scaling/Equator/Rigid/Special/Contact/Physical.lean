module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Pair
import Mathlib.Tactic.Choose

/-! Choose the contact on the physical mesh before selecting a word.
Both boundaries are expressed as fractions of the same terminal wall. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole

open Critical NonGaussian Filter Stress.Fixed.Construction
open Selection Selection.Observation Selection.Observation.Estimate
open Discrete.Cover
open Discrete.Common (TensorWindow)
open Discrete.Change.Coarse (trajectory)
open Trace (Motion)
open scoped Topology
open Speed (spacing error)
open Response (mesh)
open Peak.Wall (terminal initial)

variable {ν : Mesh.Grid.Law} {S : LatticeFamily} {k : ℕ} {α κ A D ξ σ : ℝ}

theorem physical (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hk : 4 ≤ (k:ℝ)) (hp : Mesh.Parameters α κ) (hA : 0 ≤ A)
    (ht : TensorWindow (trajectory ν k hk D α κ A) ξ)
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hσ : 0 < σ) :
    let V := trajectory ν k hk D α κ A
    ∃ (b : Rates) (E : ℝ) (c : ℝ → ℝ → ℝ), 0 < E ∧
      ∀ (i : Separate.Test) (g : ℝ), 0 < g → g ≤ 1 → FixedRadius ν i g →
      ∃ Z > (0:ℝ), ∀ᶠ T in atTop, ∃ W > (0:ℝ), ∀ᶠ t in atTop, ∀ q : Motion,
        let a := spacing t
        let M := horizon a (error ξ t ^ σ)
        let r := Contact.width ξ (3*σ) t
        |weighted ν q a (V t) (wordRadius a g) M r i +
          c T t * Special.contact (boxLaw hν S t) q i| ≤
          (∏ j, Contact.size (i.f j)) *
          budget b i.n E (noise V T⁻¹ t) (1/g) (64*T) (64/g)
            ((256/g)/T) ((262144/g)/T) Z W := by
  intro V
  obtain ⟨b,hb⟩ := estimate hν
  obtain ⟨E,hE,hp'⟩ := tensor_fraction hν hk D hp hA ht hξ
  choose! c hc using fun T t : ℝ =>
    hb (m := initial T⁻¹ t) (U := V t) (E := E) (spacing t)
  refine ⟨b,E,c,hE,?_⟩
  intro i g hg hg₁ hi
  obtain ⟨Z,hZ,hz⟩ := ratios hν b hg
  refine ⟨Z,hZ,?_⟩
  have hv : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (4*(64/g)),
    (hv.const_mul 2048).eventually_le_const (by rw [mul_zero]; exact hg),
    (hv.const_mul b.B).eventually_le_const (by rw [mul_zero]; positivity : b.B*0 < g/64)]
    with T hT hθ h₀ h₁
  have hρ := inv_pos.mpr hT
  obtain ⟨W,hW,hw⟩ := hz T hT
  refine ⟨W,hW,?_⟩
  filter_upwards [hw,hp' _ hρ,hp' _ hT,force_fraction hν hk D hp hA _ hρ,
    geometry hξ hξ₁ hσ hi hg hg₁ hρ h₀ h₁ hθ,eventually_ge_atTop (0:ℝ)]
    with t hw ht₁ ht₂ hf hl ht₀
  intro q a M r
  obtain ⟨⟨w,K,hU⟩,hv,hd,hv'⟩ := hf
  have hy := noise_nonneg V T⁻¹ t
  have hn := budget_nonneg b i.n hE.le hy
    (by positivity : 0 ≤ 1/g) (by positivity : 0 ≤ 64*T) (by positivity : 0 ≤ 64/g)
    (by positivity : 0 ≤ (256/g)/T) (by positivity : 0 ≤ (262144/g)/T) hZ.le hW.le
  refine sum_error hν hS i q ht₀ hn ?_
  intro x hx
  have p := hl x hx
  have h := hc T t (le_trans (by decide : 1 ≤ 2) p.inner) p.small hE.le hU.cubic
    ht₁.1 ht₁.2.1 ht₁.2.2.2 hy hU (symmetric ν hk D α κ A t)
    ht₂.2.1 ht₂.2.2.1 ht₂.2.2.2 hv hd hv' i.l x q (by positivity : 0 ≤ 1/g) p
  have hu := (varianceUnit ν (Threshold.twoPoint_nonneg hν) (mesh (terminal t))).property
  rw [abs_mul,abs_of_nonneg (pow_nonneg hu.le _)]
  exact (mul_le_mul_of_nonneg_left h (pow_nonneg hu.le i.n)).trans (hw i.n hE.le hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole
