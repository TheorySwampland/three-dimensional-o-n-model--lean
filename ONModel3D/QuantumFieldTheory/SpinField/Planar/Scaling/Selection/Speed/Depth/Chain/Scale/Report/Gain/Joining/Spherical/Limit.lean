module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Label

/-! Read moving Hilbert vectors by scalar tests at fixed separated point words. Pointwise convergence of the ordinary densities suffices for these readings. -/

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
open Network.Flow.Cut (Label Combination)
open Insertion.Radial (inner_vector spin)
open scoped Topology

variable {I : Type*} {l : Filter I} {k : I → Kernel 2} {δ : I → ℝ}
    {v : ∀ i, Hall (k i) (δ i)} {v₀ : Hall K Δ}

def PointLimit (l : Filter I) (k : I → Kernel 2) (K : Kernel 2) : Prop :=
  ∀ n (a : Fin n → Fin 2), ∀ x : Config 2 n, Function.Injective x →
    Tendsto (fun i => k i n a x) l (𝓝 (K n a x))

def Along (l : Filter I) (v : ∀ i, Hall (k i) (δ i)) (v₀ : Hall K Δ) : Prop :=
  ∀ w : Label, Tendsto (fun i => ⟪point (k i) (δ i) w,v i⟫) l (𝓝 ⟪point K Δ w,v₀⟫)

theorem Along.test (h : Along l v v₀) (q : Combination) :
    Tendsto (fun i => ⟪labels (k i) (δ i) q,v i⟫) l (𝓝 ⟪labels K Δ q,v₀⟫) := by
  simp only [labels,Cut.evaluate,Finsupp.linearCombination_apply,Finsupp.sum,
    sum_inner,real_inner_smul_left]
  exact tendsto_finsetSum _ fun j _ => (h j).const_mul _

theorem Along.sub {w : ∀ i, Hall (k i) (δ i)} {w₀ : Hall K Δ}
    (h : Along l v v₀) (hw : Along l w w₀) :
    Along l (fun i => v i - w i) (v₀ - w₀) := by
  intro a
  simp only [inner_sub_right]
  exact (h a).sub (hw a)

theorem Along.smul {c : I → ℝ} {c₀ : ℝ} (h : Along l v v₀) (hc : Tendsto c l (𝓝 c₀)) :
    Along l (fun i => c i • v i) (c₀ • v₀) := by
  intro a
  simp only [real_inner_smul_right]
  exact hc.mul (h a)

theorem point_pair (hc : (magneticExtension K).IsConformal (fun _ => Δ)) (a b : Label) :
    ⟪point K Δ a,point K Δ b⟫ = (a.val.scale Δ)⁻¹ *
      K _ (Fin.append a.val.label b.val.label) (Fin.append a.val.outer b.val.point) := by
  rw [point,point,inner_vector hc,Insertion.Radial.pairing,spin,magneticExtension_spin]
  rfl

theorem point_along (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hi : ∀ᶠ i in l, (magneticExtension (k i)).IsConformal (fun _ => δ i))
    (hd : Tendsto δ l (𝓝 Δ)) (hp : PointLimit l k K) (b : Label) :
    Along l (fun i => point (k i) (δ i) b) (point K Δ b) := by
  intro a
  have hs : Tendsto (fun i => a.val.scale (δ i)) l (𝓝 (a.val.scale Δ)) := by
    unfold Insertion.Radial.Word.scale
    exact tendsto_finsetProd _ fun j _ => tendsto_const_nhds.rpow (hd.const_mul 2)
      (Or.inl (Stress.Geometry.radius_pos (a.val.nonzero j)).ne')
  rw [point_pair hc]
  exact ((hs.inv₀ (a.val.scale_pos Δ).ne').mul (hp _ _
    _ (a.val.joint_distinct b.val))).congr' (hi.mono fun _ h => (point_pair h a b).symm)

theorem label_along (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hi : ∀ᶠ i in l, (magneticExtension (k i)).IsConformal (fun _ => δ i))
    (hd : Tendsto δ l (𝓝 Δ)) (hp : PointLimit l k K) (q : Combination) :
    Along l (fun i => labels (k i) (δ i) q) (labels K Δ q) := by
  intro a
  simp only [labels,Cut.evaluate,Finsupp.linearCombination_apply,Finsupp.sum,
    inner_sum,real_inner_smul_right]
  exact tendsto_finsetSum _ fun j _ => (point_along hc hi hd hp j a).const_mul _

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
