module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Applied
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Gap

/-! Uniform decorrelation from a marked expansion at any prescribed height. The ordinary gap is used at both ends, so no parity assumption is needed. -/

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

open Filter Network.Flow Decorrelation
open Equator.Rigid (normalizedKernel)
open Network.Flow.Cut (Combination Stable)
open scoped Topology

variable {I : Type*} {l : Filter I} [l.IsCountablyGenerated] [l.NeBot]
    {k : I → Kernel 2} {δ : I → ℝ} {P : I → FieldLaw 2} {G : I → Reference.Source}
    {κ : Type} [Fintype κ] {c d : κ → Combination} {D B r : ℝ}

/-- The fixed reference law controls the vacuum gap. A new marked
table may be chosen for each required exponent. -/
def Arbitrary (l : Filter I) (k : I → Kernel 2) (δ : I → ℝ)
    (Q : FieldLaw 2) (Δ : ℝ) : Prop :=
  ∀ D : ℝ, 2 ≤ D → ∃ B > (2:ℝ), ∃ r > (0:ℝ), r < (B⁻¹)^D ∧
    ∃ (n : ℕ) (c d : Fin n → Combination),
      Stable l r (fun i => radial (k i) (δ i) B) (radial (normalizedKernel Q) Δ B)
        (fun i => labels (k i) (δ i)) (Cut.reference Q Δ) c d

theorem exposed (s : Spectrum Q Δ)
    (hf : ∀ᶠ i in l, Reference.Generates (G i) (P i) ∧ Data (P i) (k i) (δ i))
    (hb : CompactBound l k δ) (hm : Fourth l P)
    (hB : 2 < B) (hD : 2 ≤ D) (hr : 0 < r) (hh : r < (B⁻¹)^D)
    (h : Stable l r (fun i => radial (k i) (δ i) B) (radial (normalizedKernel Q) Δ B)
      (fun i => labels (k i) (δ i)) (Cut.reference Q Δ) c d) :
    ∃ C θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ᶠ i in l, Exposed (P i) B C ((B⁻¹)^D) θ := by
  have h₁ := one_lt_two.trans hB
  have h₂ := inv_pos.mpr (zero_lt_one.trans h₁)
  have h₃ := inv_lt_one_of_one_lt₀ h₁
  obtain ⟨p,hp,he⟩ := Network.Height.band_eq s.system 0
  obtain ⟨γ,hγ,hγ'⟩ := exists_between (lt_min hp (zero_lt_two.trans_le hD))
  have hgap := he p hp.le (by rw [zero_add])
  have hθ := hh.trans (Real.rpow_lt_rpow_of_exponent_gt h₂ h₃ (lt_min_iff.mp hγ').2)
  have hq := Real.rpow_lt_one h₂.le h₃ (zero_lt_two.trans_le hD)
  have hw := approximation s.system.geometry.conformal hf hb hm h.pair
  have hv : ∀ᶠ i in l, point (k i) (δ i) Cut.blank = vacuum (k i) (δ i) :=
    .of_forall fun _ => rfl
  have ha := Cut.vacuum_removal s h₁ hγ (lt_min_iff.mp hγ').1 hgap hv
  obtain ⟨m,L,C,f,_,hC,hu⟩ := h.bounded hw hr hh hq hθ hθ
    (Cut.high s h₁ (zero_le_two.trans hD) (Cut.reference_dense Q Δ)) ha ha
    (hf.mono fun _ hi => step_fixed hi.2 h₁)
    (.of_forall fun _ _ _ => Submodule.mem_top)
  have hθ₀ := Real.rpow_nonneg h₂.le γ
  refine ⟨(C+1)^2,_,hθ₀,Real.rpow_lt_one h₂.le h₃ hγ,?_⟩
  filter_upwards [hf,hu,h.nearby] with i hi hu' hn
  refine Paired.exposed hu'.1 (zero_le_one.trans hC) (Real.rpow_nonneg h₂.le D)
    hθ₀ hn.1 (step_fixed hi.2 h₁) (vacuum_unit hi.2) (paired hi.2 hi.1 hB ?_)
  intro j
  obtain ⟨X,hX,hX'⟩ := hu'.2 j
  exact ⟨X,hX hi.2,hX'⟩

theorem cuts (s : Spectrum Q Δ)
    (hf : ∀ᶠ i in l, Reference.Generates (G i) (P i) ∧ Data (P i) (k i) (δ i))
    (hb : CompactBound l k δ) (hm : Fourth l P) (h : Arbitrary l k δ Q Δ) :
    Cuts l P := by
  intro m hm'
  have hd : 2 ≤ ((4*m : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 4*m)
  obtain ⟨B,hB,r,hr,hh,n,c,d,hs⟩ := h _ hd
  obtain ⟨C,θ,hθ,hθ',he⟩ := exposed s hf hb hm hB hd hr hh hs
  refine ⟨B,one_lt_two.trans hB,C,_,θ,Real.rpow_nonneg
    (inv_nonneg.mpr (zero_le_two.trans hB.le)) _,?_,hθ,hθ',he⟩
  rw [Real.rpow_natCast,inv_pow]

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
