module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder.Cap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Each end cap is continuous for convergence on one vector
or on one adjoint vector. Its constant may depend on the fixed
height. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel

open QFTInfra.Foundation NonGaussian Critical MeasureTheory Filter
open Equator.Loop.Time.Light.Plane (origin Hilbert nested_le)
open Axis.Purity.Insert (Grid Column)
open Axis.Purity.Insert.Rotation (cellValue π)
open Planar.Recovery.Plane.Cone.Physical (translation)
open Cylinder (point Regular cap capPrice)
open scoped Topology InnerProductSpace ComplexConjugate

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {u : Ultrafilter ℕ} {t : ℕ → ℝ} {g : Grid hν u t}
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (K : Column g) {V : Point 2 → Point 2} {s b r : ℝ}

local notation "Ω" => origin hν (nested_le u hW) g.tends
local notation "H" => Hilbert hν (nested_le u hW) g.tends
local notation "R" => travel (translation hν hW g.tends)

private theorem bound (hV : Continuous V) (hs : 0 < s) (hr : 0 < r) :
    ∃ C : ℝ, ∀ {a b f : ℝ} {z : ℂ}, r ≤ a → r ≤ b → |f| ≤ 5*s → ‖z‖ ≤ 5*s →
      ∀ w x : H, ‖∑ j, V (point f z) j •
        conj (Opening.element hW K 2 j (point f z) a b w x)‖ ≤ C * (‖w‖ * ‖x‖) := by
  obtain ⟨D,_,hd⟩ := price hV hs
  obtain ⟨M,_,hm⟩ := Inversion.cell_bound hW K
  refine ⟨D*(M*r^(-(3:ℝ))),?_⟩
  intro a b f z ha hb hf hz w x
  rw [mul_assoc]
  have hy : ‖point f z‖ ≤ 5*s := (Cylinder.norm_le _).trans (max_le hz hf)
  refine hd _ hy _ _ fun j => ?_
  rw [element_norm]
  refine (norm_inner_le_norm ..).trans ?_
  refine (mul_le_mul_of_nonneg_left
    ((cellValue hW K (π j) (π 2) a b).le_of_opNorm_le (hm _ _ hr ha hb) _) (norm_nonneg _)).trans_eq ?_
  rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
  ring

private theorem below_sub (V : Point 2 → Point 2) (s b : ℝ) (x : H) (A B : H →L[ℂ] H) :
    below hW K V s b x (B-A) = below hW K V s b x B - below hW K V s b x A := by
  rw [eq_sub_iff_add_eq]
  rw [← below_add,sub_add_cancel]

private theorem above_sub (V : Point 2 → Point 2) (s b : ℝ) (w : H) (A B : H →L[ℂ] H) :
    above hW K V s b w (B-A) = above hW K V s b w B - above hW K V s b w A := by
  rw [eq_sub_iff_add_eq,← above_add,sub_add_cancel]

set_option maxHeartbeats 900000 in
theorem cap_tendsto (hV : Continuous V) (hs : 0 < s) (he : s = 3*b)
    (hr : 0 < r) (hr' : r ≤ s/50) (x w : H)
    {ι : Type*} {l : Filter ι} {B : ι → H →L[ℂ] H} {A : H →L[ℂ] H}
    (h₁ : Tendsto (fun i => B i Ω) l (𝓝 (A Ω)))
    (h₂ : Tendsto (fun i => (B i).adjoint w) l (𝓝 (A.adjoint w))) :
    Tendsto (fun i => cap s r (below hW K V s b x (B i))) l
      (𝓝 (cap s r (below hW K V s b x A))) ∧
    Tendsto (fun i => cap s r (above hW K V s b w (B i))) l
      (𝓝 (cap s r (above hW K V s b w A))) := by
  obtain ⟨C,hC⟩ := bound hW K hV hs hr
  have reg := regular hW K hV hs he hr hr' x w
  constructor
  · have hl := (((tendsto_iff_norm_sub_tendsto_zero.mp h₁).mul_const ‖x‖).const_mul C).const_mul
      (capPrice s)
    rw [zero_mul,mul_zero,mul_zero] at hl
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ?_ hl)
    intro i
    rw [← Cylinder.cap_sub hs hr (reg _).1 (reg _).1,← below_sub]
    apply Cylinder.cap_bound hs hr
    intro τ hτ z hz
    have ht : r ≤ s-τ-b := by linarith only [hr',he,hτ.2,hs]
    have hu : |s-τ| ≤ 5*s := abs_le.mpr ⟨by linarith [hτ.2],by linarith [hτ.1]⟩
    exact hC hτ.1 ht hu hz ((B i - A) Ω) x
  have hl := (((tendsto_iff_norm_sub_tendsto_zero.mp h₂).const_mul ‖Ω‖).const_mul C).const_mul
    (capPrice s)
  rw [mul_zero,mul_zero,mul_zero] at hl
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ?_ hl)
  intro i
  rw [← Cylinder.cap_sub hs hr (reg _).2 (reg _).2,← above_sub]
  apply Cylinder.cap_bound hs hr
  intro τ hτ z hz
  have ht : r ≤ b := by linarith only [hr',he,hs]
  have hu : |s+τ| ≤ 5*s := abs_le.mpr ⟨by linarith [hτ.1],by linarith [hτ.2]⟩
  simpa only [above,map_sub,_root_.sub_apply] using hC ht hτ.1 hu hz Ω ((B i-A).adjoint w)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel
end
