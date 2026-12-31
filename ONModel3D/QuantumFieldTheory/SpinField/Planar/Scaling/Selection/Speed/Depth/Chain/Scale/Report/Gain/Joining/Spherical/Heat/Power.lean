module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Heat.Truncate

/-! Bound the exterior reading through bounded interior tests at every depth. -/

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

namespace Heat

open Filter Network.Flow
open Equator.Rigid (normalizedKernel)
open Stress.Insertion.Radial (flow_symm)

def Damping (s : Data Q K Δ) (B C D : ℝ) : Prop :=
  ∀ R : Spacing, ∀ F : Outer s 0 R, ∀ n : ℕ,
    ‖(radial K Δ B ^ n) (outward s 0 R F)‖ ≤
      C * ((∫ ω, |(F : Ambient Q) ω| ∂Q.toMeasure) + ((B⁻¹)^D)^n * ‖F‖)

theorem outer_power (s : Data Q K Δ) {B C D L θ : ℝ}
    {ι : Type} {f : ι → Hall K Δ} (hB : 1 < B) (hC : 0 ≤ C)
    (hf : ∀ j, Cut.Bounded (Test s) L (f j))
    (hu : Cut.Estimate (radial K Δ B) (vacuum K Δ) ⊤ f ((B⁻¹)^D) θ θ L C) :
    Damping s B C D := by
  intro R F n
  have hi := (Lp.memLp (F : Ambient Q)).integrable (by norm_num)
  refine (hu.high _ (∫ ω, |(F : Ambient Q) ω| ∂Q.toMeasure)
    (integral_nonneg fun _ => abs_nonneg _) ?_ n).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (outward_norm s 0 R F)
        (pow_nonneg (Real.rpow_nonneg (unit_inv hB).1.le _) _))) hC)
  intro m i
  obtain ⟨A,hA,ha⟩ := hf i
  have ht := Multiple.Expansion.unit_pow (unit_inv hB) m
  let p : Spacing := ⟨R.val * (B⁻¹ ^ m),mul_pos R.property ht.1⟩
  obtain ⟨U,Z,hU,hZ,hz⟩ := (hA L ha p).1
  rw [← hU,step_pow s hB,← flow_symm s.conformal s.bounded ht,← step_pow s hB,
    cross_power s hB (n := m) (r := p) (R := R) rfl U F,
    inner_ae hZ (Filter.EventuallyEq.rfl),← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_of_nonneg (.of_forall fun ω => abs_nonneg _) (hi.abs.const_mul L)
      (.of_forall fun ω => ?_))
  change |Z ω * (F : Ambient Q) ω| ≤ L * |(F : Ambient Q) ω|
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hz ω) (abs_nonneg _)

variable {I : Type*} {l : Filter I} [l.IsCountablyGenerated] [l.NeBot]
    {k : I → Kernel 2} {δ : I → ℝ} {P : I → FieldLaw 2} {G : I → Reference.Source}

theorem damping (s : Spectrum Q Δ)
    (hf : ∀ᶠ i in l, Reference.Generates (G i) (P i) ∧ Data (P i) (k i) (δ i))
    (hb : CompactBound l k δ) (hm : Fourth l P) (ha : Arbitrary l k δ Q Δ)
    {D : ℝ} (hD : 2 ≤ D) :
    ∃ B > (1:ℝ), ∃ C ≥ (1:ℝ), ∀ᶠ i in l, ∀ v : Data (P i) (k i) (δ i),
      Damping v B C D := by
  obtain ⟨B,hB,r,hr,hh,n,c,d,h⟩ := ha D hD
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
  refine ⟨B,h₁,C,hC,?_⟩
  filter_upwards [hu] with i hi v
  refine outer_power v h₁ (zero_le_one.trans hC) ?_ hi.1
  intro j
  obtain ⟨X,hX,hX'⟩ := hi.2 j
  exact ⟨X,hX v,hX'⟩

end Heat

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
