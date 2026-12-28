module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Core
public import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Tactic.Positivity

/-! Realize the spatial norm as a subspace of an ℓ¹ sum of genuine
L² spaces. Only summability of the predicted finite words is needed
to put the common invariant core in this norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit

open Reference Filter Finset
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

structure Spatial (hk : K.push q = q) (w : ℕ → ℝ) : Prop where
  weight : ∀ n, 1 ≤ w n
  finite : ∀ (t : ℕ) (S : Finset Site) (a : (↥S → A) → ℝ),
    Summable ((source hk).amount cubes w ((step hk ^ t) ((Hilbert.tests q).expand S a)))

namespace Spatial

variable {w : ℕ → ℝ} (h : Spatial hk w)

def component (hk : K.push q = q) (w : ℕ → ℝ) (j : ℕ) : Hilbert q →L[ℝ] Hilbert q :=
  w j • (source hk).slice cubes j

include h in
theorem mem {f : Hilbert q} (hf : f ∈ core hk) :
    Memℓp (fun j => component hk w j f) 1 := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨t,S,a,rfl⟩ := hg
    apply memℓp_gen
    simp only [ENNReal.toReal_one,Real.rpow_one]
    refine (h.finite t S a).congr fun j => ?_
    rw [component,_root_.smul_apply,norm_smul_of_nonneg (zero_le_one.trans (h.weight j))]
    rfl
  | zero =>
    simp only [map_zero]
    exact zero_mem_ℓp'
  | add f g _ _ hf hg =>
    simp only [map_add]
    exact hf.add hg
  | smul c f _ hf =>
    simp only [map_smul]
    exact hf.const_smul c

def pack : core hk →ₗ[ℝ] lp (fun _ : ℕ => Hilbert q) 1 where
  toFun f := ⟨fun j => component hk w j f.val,h.mem f.property⟩
  map_add' := by
    intro f g
    apply lp.ext
    exact funext fun j => map_add (component hk w j) _ _
  map_smul' := by
    intro c f
    apply lp.ext
    exact funext fun j => map_smul (component hk w j) c _

theorem sum (f : core hk) :
    HasSum ((source hk).amount cubes w f.val) ‖h.pack f‖ := by
  have he := lp.hasSum_norm (by norm_num) (h.pack f)
  simp only [ENNReal.toReal_one,Real.rpow_one] at he
  refine he.congr_fun fun j => ?_
  change w j * ‖(source hk).slice cubes j f.val‖ = ‖w j • (source hk).slice cubes j f.val‖
  rw [norm_smul_of_nonneg (zero_le_one.trans (h.weight _))]

theorem lower (f : core hk) : ‖f.val‖ ≤ ‖h.pack f‖ := by
  refine le_of_tendsto (converge hk f.property).norm (Eventually.of_forall fun n => ?_)
  rw [← Sample.sum_slice]
  refine (norm_sum_le _ _).trans (le_trans ?_ ((h.sum f).summable.sum_le_tsum (range (n+1))
    (fun j _ => mul_nonneg (zero_le_one.trans (h.weight j)) (norm_nonneg _)) |>.trans_eq
    (h.sum f).tsum_eq))
  exact sum_le_sum fun j _ => le_mul_of_one_le_left (norm_nonneg _) (h.weight j)

theorem injective : Function.Injective h.pack := by
  intro f g he
  apply sub_eq_zero.mp
  have hu := h.lower (f-g)
  rw [map_sub,he,sub_self,norm_zero] at hu
  exact Subtype.ext (norm_le_zero_iff.mp hu)

abbrev Space := ↥h.pack.range

def encode : core hk ≃ₗ[ℝ] h.Space := LinearEquiv.ofInjective h.pack h.injective

theorem norm_encode (f : core hk) : ‖h.encode f‖ = ‖h.pack f‖ := rfl

def embed : h.Space →L[ℝ] Hilbert q :=
  ((core hk).subtype.comp h.encode.symm.toLinearMap).mkContinuous 1 (by
    intro x
    obtain ⟨f,rfl⟩ := h.encode.surjective x
    rw [one_mul]
    change ‖(h.encode.symm (h.encode f)).val‖ ≤ _
    rw [LinearEquiv.symm_apply_apply]
    exact h.lower f)

theorem embed_encode (f : core hk) : h.embed (h.encode f) = f.val :=
  congrArg Subtype.val (h.encode.symm_apply_apply f)

theorem embed_injective : Function.Injective h.embed := by
  intro x y he
  obtain ⟨f,rfl⟩ := h.encode.surjective x
  obtain ⟨g,rfl⟩ := h.encode.surjective y
  rw [h.embed_encode,h.embed_encode] at he
  exact congrArg h.encode (Subtype.ext he)

end Spatial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit
