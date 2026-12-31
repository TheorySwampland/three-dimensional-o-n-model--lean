module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cut

/-! A single neighborhood for all separated point words supplies both the pointwise and the simultaneous marked bounds required by the spectral cutoff. -/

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

open Network.Flow Filter
open Network.Flow.Cut (Label Combination gram scene)
open Equator.Rigid (normalizedLaw normalizedKernel)
open scoped Topology

variable {I : Type*} {l : Filter I} {k : I → Kernel 2} {δ : I → ℝ}
    {P : I → FieldLaw 2} {κ : Type} [Fintype κ] {c d : κ → Combination} {B r : ℝ}

def rate (W : Label → Label → ℝ) (p q : Combination) : ℝ :=
  ∑ a ∈ p.support, ∑ b ∈ q.support, |p a| * (|q b| * W a b)

theorem rate_nonneg {W : Label → Label → ℝ} (hw : ∀ a b, 0 ≤ W a b) (p q : Combination) :
    0 ≤ rate W p q :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (hw a b))

theorem rate_apply {W : Label → Label → ℝ} {C : ℝ} (T : Hall K Δ →L[ℝ] Hall K Δ)
    (h : ∀ a b, ‖⟪point K Δ a,T (point K Δ b)⟫‖ ≤ W a b * C) (p q : Combination) :
    ‖⟪labels K Δ p,T (labels K Δ q)⟫‖ ≤ rate W p q * C := by
  simp only [labels,Cut.evaluate,Finsupp.linearCombination_apply,Finsupp.sum,
    map_sum,map_smul,sum_inner,real_inner_smul_left]
  simp only [inner_sum,real_inner_smul_right]
  rw [rate,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_mul,Real.norm_eq_abs,← Finset.mul_sum, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [norm_mul,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h _ _) (abs_nonneg _)

/-- The envelope may depend on both end words, including all support
separations, but the height and the parameter neighborhood are common. -/
def Marked (l : Filter I) (k : I → Kernel 2) (δ : I → ℝ)
    (B r : ℝ) (c d : κ → Combination) : Prop :=
  ∃ W : Label → Label → ℝ, (∀ a b, 0 ≤ W a b) ∧ ∀ᶠ i in l, ∀ a b n,
    ‖⟪point (k i) (δ i) a,(scene (radial (k i) (δ i) B)
      (labels (k i) (δ i)) c d).chain n (point (k i) (δ i) b)⟫‖ ≤ W a b * r^n

theorem stable (s : Data Q K Δ) (hi : ∀ᶠ i in l, Data (P i) (k i) (δ i))
    (hd : Tendsto δ l (𝓝 Δ)) (hp : PointLimit l k K) (hB : 1 < B)
    (hcd : IsUnit (gram (labels K Δ) c d)) (hm : Marked l k δ B r c d) :
    Cut.Stable l r (fun i => radial (k i) (δ i) B) (radial K Δ B)
      (fun i => labels (k i) (δ i)) (labels K Δ) c d := by
  have hu := label_along s.conformal (hi.mono fun _ hi' => hi'.conformal) hd hp
  obtain ⟨W,hw,h⟩ := hm
  refine ⟨fun x y => (hu y).test x,hcd,?_,?_⟩
  · intro x y
    refine ⟨fun n => (marked_limit hu s hi hd hB hcd y n).test x,
      rate W x y,rate_nonneg hw x y,?_⟩
    filter_upwards [h] with i h' n
    exact rate_apply _ (fun a b => h' a b n) x y
  filter_upwards [hi,h] with i hi' h'
  exact ⟨Insertion.Radial.flow_symm hi'.conformal hi'.bounded (unit_inv hB),
    point_covers _ _ _,fun x y => ⟨rate W x y,rate_nonneg hw x y,
      fun n => rate_apply _ (fun a b => h' a b n) x y⟩⟩

def Heights (l : Filter I) (k : I → Kernel 2) (δ : I → ℝ)
    (Q : FieldLaw 2) (Δ : ℝ) : Prop :=
  ∀ D : ℝ, 2 ≤ D → ∃ B > (2:ℝ), ∃ r > (0:ℝ), r < (B⁻¹)^D ∧
    ∃ (n : ℕ) (c d : Fin n → Combination), IsUnit (gram (Cut.reference Q Δ) c d) ∧
      Marked l k δ B r c d

theorem arbitrary (s : Spectrum Q Δ) (hi : ∀ᶠ i in l, Data (P i) (k i) (δ i))
    (hd : Tendsto δ l (𝓝 Δ)) (hp : PointLimit l k (normalizedKernel Q))
    (h : Heights l k δ Q Δ) : Arbitrary l k δ Q Δ := by
  have h₀ : Data (normalizedLaw Q) (normalizedKernel Q) Δ :=
    ⟨s.system.regular.products,s.system.moments,s.system.normalized,
      s.system.geometry.conformal,s.system.geometry.bounded⟩
  intro D hD
  obtain ⟨B,hB,r,hr,hh,n,c,d,hcd,hm⟩ := h D hD
  exact ⟨B,hB,r,hr,hh,n,c,d,stable h₀ hi hd hp (one_lt_two.trans hB) hcd hm⟩

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
