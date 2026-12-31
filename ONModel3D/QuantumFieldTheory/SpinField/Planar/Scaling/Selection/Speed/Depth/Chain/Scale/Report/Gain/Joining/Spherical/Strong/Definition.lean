module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Chain

/-! Strong convergence on changing magnetic Hilbert spaces is tested against all bounded weakly convergent vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

open Filter Network.Flow
open Network.Flow.Cut (Combination Label norm_of_pair)
open Stress.Insertion.Radial (Band UnitRadius flow flow_symm flow_contract)
open scoped Topology


variable {I : Type*} {l : Filter I} {k : I → Kernel 2} {δ : I → ℝ}
    {P : I → FieldLaw 2}
    {v w : ∀ i, Hall (k i) (δ i)} {v₀ w₀ : Hall K Δ}
    {B p q d D : ℝ}


structure Strong (l : Filter I) (v : ∀ i, Hall (k i) (δ i)) (v₀ : Hall K Δ) : Prop where
  weak : Weak l v v₀
  test : ∀ {w : ∀ i, Hall (k i) (δ i)} {w₀ : Hall K Δ}, Weak l w w₀ →
    Tendsto (fun i => ⟪v i,w i⟫) l (𝓝 ⟪v₀,w₀⟫)

theorem Weak.along (h : Weak l v v₀) : Along l v v₀ := by
  intro a
  rw [real_inner_comm]
  exact (h.2 a).congr fun _ => real_inner_comm ..

theorem weak_of_along (hb : ∃ C, ∀ᶠ i in l, ‖v i‖ ≤ C) (h : Along l v v₀) :
    Weak l v v₀ := by
  refine ⟨hb,fun a => ?_⟩
  rw [real_inner_comm]
  exact (h a).congr fun _ => real_inner_comm ..

theorem Weak.sub (h : Weak l v v₀) (g : Weak l w w₀) :
    Weak l (fun i => v i - w i) (v₀-w₀) := by
  obtain ⟨A,hA⟩ := h.1
  obtain ⟨B,hB⟩ := g.1
  refine weak_of_along ⟨A+B,?_⟩ (h.along.sub g.along)
  filter_upwards [hA,hB] with i ha hb
  exact (norm_sub_le _ _).trans (add_le_add ha hb)

theorem Strong.sub (h : Strong l v v₀) (g : Strong l w w₀) :
    Strong l (fun i => v i - w i) (v₀-w₀) := by
  refine ⟨h.weak.sub g.weak,fun {y y₀} hy => ?_⟩
  simp only [inner_sub_left]
  exact (h.test hy).sub (g.test hy)

theorem Strong.norm (h : Strong l v v₀) : Tendsto (fun i => ‖v i‖) l (𝓝 ‖v₀‖) :=
  norm_of_pair (h.test h.weak)

theorem Strong.smul (h : Strong l v v₀) {c : I → ℝ} {c₀ : ℝ} (hc : Tendsto c l (𝓝 c₀)) :
    Strong l (fun i => c i • v i) (c₀ • v₀) := by
  have ht := hc.norm.mul h.norm
  refine ⟨weak_of_along ?_ (h.weak.along.smul hc),fun {y y₀} hy => ?_⟩
  · refine ⟨‖c₀‖ * ‖v₀‖ + 1,?_⟩
    simpa only [norm_smul] using ht.eventually_le_const (lt_add_one _)
  simp only [real_inner_smul_left]
  exact hc.mul (h.test hy)

structure Motion (l : Filter I) (P : I → FieldLaw 2) (k : I → Kernel 2) (δ : I → ℝ)
    (Q : FieldLaw 2) (K : Kernel 2) (Δ : ℝ) : Prop where
  base : Data Q K Δ
  near : ∀ᶠ i in l, Data (P i) (k i) (δ i)
  exponent : Tendsto δ l (𝓝 Δ)
  pair : ∀ x y : Combination, Tendsto
    (fun i => ⟪labels (k i) (δ i) x,labels (k i) (δ i) y⟫) l
    (𝓝 ⟪labels K Δ x,labels K Δ y⟫)

variable (u : Motion l P k δ Q K Δ)

theorem Motion.of_point (s : Data Q K Δ)
    (hi : ∀ᶠ i in l, Data (P i) (k i) (δ i))
    (hd : Tendsto δ l (𝓝 Δ)) (hp : PointLimit l k K) :
    Motion l P k δ Q K Δ :=
  ⟨s,hi,hd,fun x y => (label_along s.conformal (hi.mono fun _ h => h.conformal) hd hp y).test x⟩

include u

theorem Motion.label (x : Combination) :
    Strong l (fun i => labels (k i) (δ i) x) (labels K Δ x) :=
  ⟨weak_labels u.pair x,fun {_ _} h => h.along.test x⟩

theorem Weak.step (h : Weak l v v₀) (hB : 1 < B) :
    Weak l (fun i => radial (k i) (δ i) B (v i)) (radial K Δ B v₀) := by
  obtain ⟨C,hC⟩ := h.1
  refine weak_of_along ⟨C,?_⟩ (h.along.step u.base u.near u.exponent hB)
  filter_upwards [hC,u.near] with i hc hi
  exact (flow_contract hi.conformal hi.bounded (unit_inv hB) _).trans hc

theorem Strong.step (h : Strong l v v₀) (hB : 1 < B) :
    Strong l (fun i => radial (k i) (δ i) B (v i)) (radial K Δ B v₀) := by
  refine ⟨h.weak.step u hB,fun {y y₀} hy => ?_⟩
  rw [radial,flow_symm u.base.conformal u.base.bounded (unit_inv hB)]
  exact (h.test (hy.step u hB)).congr' (u.near.mono fun _ hi =>
    (flow_symm hi.conformal hi.bounded (unit_inv hB) _ _).symm)

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
