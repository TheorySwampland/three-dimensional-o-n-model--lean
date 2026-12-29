module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Clamp.Inner.Magnetic.Approx
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Clamp.Inner.Sites.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Upgrade

/-! The actual outer coefficient is obtained from an inner conditional
coefficient and the two regularized outer label masses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp.Inner.Magnetic

open Critical Filter MeasureTheory Set UniqueCFT.Entropy Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Entry (Head Rim head rim)
open Recovery.Plane (Realization)
open scoped Matrix.Norms.L2Operator Topology

private theorem coefficient_smul {X U Y Z : Type}
    [Fintype X] [Fintype U] [Fintype Y] [Fintype Z] [DecidableEq X]
    (m : Z → ℝ) (q : Inner.Table X U Y Z) (T : Matrix X X ℂ)
    (f g : Inner.Signal X U Y Z) (z : Z) (c : ℂ) :
    coefficient m q (c • T) f g z = c * coefficient m q T f g z := by
  simp only [coefficient,jointCoefficient,form,map_smul,smul_apply,
    inner_smul_right,← Finset.mul_sum,mul_div_assoc]

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {g : Ξ → Field 2} {ν : ProbabilityMeasure Config} {μ : FieldLaw 2}
    {F : ℕ → Config → Field 2} {V : Ultrafilter Index}

set_option maxHeartbeats 700000 in
/-- Passing from bounded inner matrices and the true conditional table
to the lifted matrix and regularized outer label denominators preserves
the complex magnetic scalar property. -/
theorem rimCoefficient
    (r : Realization ρ ν.toMeasure μ π g F) (hj : Tendsto (Prod.fst : Index → ℕ) V atTop)
    {Q A C B D : Rows.Sites} (hQA : ∀ n, Q n ⊆ A n)
    (hAC : ∀ n, A n ⊆ C n) (hCB : ∀ n, C n ⊆ B n)
    {d k : ℕ → ℕ} (hd : d ≤ k)
    {I : Type} [DecidableEq I] {L : Field 2 → I}
    (b : ∀ n, Head (B n) (D n) (k n) → I)
    (hL : ∀ i, MeasurableSet (L ⁻¹' {i}))
    (hb : Rows.Strong (A := B) (P := D) (k := k) ρ π g L b)
    (hD : Rows.Digits ρ ν μ π g (fun n => D n \ B n) k)
    (i j : I) {u : ℝ} (hu : 0 < u) (T : Rows.Table (Rows.low Q d))
    (hcoef : ∀ R : ∀ p : Index, Rows.Mat (Rows.low A k p), (∀ p, ‖R p‖ ≤ 1) →
      Multiply.Magnetic.ComplexScalar ρ μ π g V (fun p σ =>
        let n := p.1
        let q := Sites.table ν (A n) (C n) (B n) (D n) (k n)
        coefficient (massZ q) q (R p)
          (Sites.signal (hAC n) (hCB n) (k n) (b n) i)
          (Sites.signal (hAC n) (hCB n) (k n) (b n) j)
          (rim (B n) (D n) (k n) σ))) :
    Multiply.Magnetic.ComplexScalar ρ μ π g V (fun p σ =>
      Rows.rimCoefficient ν k b
        (Rows.raise (fun n => (hQA n).trans ((hAC n).trans (hCB n))) hd T) i j u p
        (rim (B p.1) (D p.1) (k p.1) σ)) := by
  let T₁ := Rows.raise hQA hd T
  obtain ⟨M₀,hM₀⟩ := T₁.bounded
  let M : ℝ := max 1 M₀
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hMC : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
  let R (p : Index) := (M : ℂ)⁻¹ • T₁.matrix p
  have hR (p : Index) : ‖R p‖ ≤ 1 := by
    have hp := (hM₀ p).trans (le_max_right 1 M₀)
    dsimp only [R]
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hM.le]
    rwa [inv_mul_le_iff₀ hM,mul_one]
  have hRT (p : Index) : T₁.matrix p = (M : ℂ) • R p := by
    dsimp only [R]
    rw [smul_smul,mul_inv_cancel₀ hMC,one_smul]
  let q (p : Index) := Sites.table ν (A p.1) (C p.1) (B p.1) (D p.1) (k p.1)
  let f₀ (p : Index) (z : Rim (B p.1) (D p.1) (k p.1)) :=
    coefficient (massZ (q p)) (q p) (R p)
      (Sites.signal (hAC p.1) (hCB p.1) (k p.1) (b p.1) i)
      (Sites.signal (hAC p.1) (hCB p.1) (k p.1) (b p.1) j) z
  let f (p : Index) (σ : Config) := f₀ p (rim (B p.1) (D p.1) (k p.1) σ)
  have hf : Multiply.Magnetic.ComplexScalar ρ μ π g V f := hcoef R hR
  have hfm (p : Index) : Measurable (f p) :=
    (measurable_of_countable (f₀ p)).comp (Entry.measurable_rim _ _ _)
  have hfB (p : Index) (σ : Config) : ‖f p σ‖ ≤ 1 :=
    norm_coefficient_le_one (Sites.table_nonneg ν (k p.1)) (hR p)
      (Sites.norm_signal_le (hAC p.1) (hCB p.1) (k p.1) (b p.1) i)
      (Sites.norm_signal_le (hAC p.1) (hCB p.1) (k p.1) (b p.1) j) _
  let m (l : I) (p : Index) (σ : Config) :=
    let v := rim (B p.1) (D p.1) (k p.1) σ
    Clamp.mass (Clamp.kernel ν.toMeasure (head (B p.1) (D p.1) (k p.1)) v) (fun x => b p.1 (x,v)) l
  have hm (l : I) : Multiply.Signal ρ μ π g Prod.fst V (m l) := hb.mass r hj hL hD l
  have hm₀ (l : I) (p : Index) (σ : Config) : 0 ≤ m l p σ :=
    Clamp.mass_nonneg (kernel_head_nonneg ν (k p.1) _) _ _
  let w (p : Index) (σ : Config) := M * ((u + m i p σ)⁻¹ * (u + m j p σ)⁻¹)
  have hMs : Multiply.Signal ρ μ π g Prod.fst V (fun _ _ => M) :=
    ⟨fun _ => measurable_const,⟨M,hM.le,fun _ _ => (abs_of_nonneg hM.le).le⟩,
      Scalar.const r.field M⟩
  have hw : Multiply.Signal ρ μ π g Prod.fst V w :=
    hMs.mul (((hm i).inv_add r.mesh r.field (hm₀ i) hu).mul
      ((hm j).inv_add r.mesh r.field (hm₀ j) hu) r.mesh r.field) r.mesh r.field
  have heq (p : Index) (σ : Config) :
      Rows.rimCoefficient ν k b
        (Rows.raise (fun n => (hQA n).trans ((hAC n).trans (hCB n))) hd T) i j u p
        (rim (B p.1) (D p.1) (k p.1) σ) = (w p σ : ℂ) * f p σ := by
    rw [Sites.rimCoefficient ν hQA hAC hCB hd b i j hu T]
    change coefficient (massZ (q p)) (q p) (T₁.matrix p)
          (Sites.signal (hAC p.1) (hCB p.1) (k p.1) (b p.1) i)
          (Sites.signal (hAC p.1) (hCB p.1) (k p.1) (b p.1) j)
          (rim (B p.1) (D p.1) (k p.1) σ) /
        (m i p σ + u : ℝ) / (m j p σ + u : ℝ) = (w p σ : ℂ) * f p σ
    rw [hRT,coefficient_smul,div_eq_mul_inv,div_eq_mul_inv,add_comm (m i p σ) u,
      add_comm (m j p σ) u]
    change (M : ℂ) * f p σ * (↑(u + m i p σ) : ℂ)⁻¹ *
      (↑(u + m j p σ) : ℂ)⁻¹ = (w p σ : ℂ) * f p σ
    simp only [w,Complex.ofReal_mul,Complex.ofReal_inv]
    ring
  have hre : Multiply.Signal ρ μ π g Prod.fst V (fun p σ => (f p σ).re) :=
    ⟨fun p => Complex.continuous_re.measurable.comp (hfm p),
      ⟨1,zero_le_one,fun p σ => (Complex.abs_re_le_norm _).trans (hfB p σ)⟩,hf.re⟩
  have him : Multiply.Signal ρ μ π g Prod.fst V (fun p σ => (f p σ).im) :=
    ⟨fun p => Complex.continuous_im.measurable.comp (hfm p),
      ⟨1,zero_le_one,fun p σ => (Complex.abs_im_le_norm _).trans (hfB p σ)⟩,hf.im⟩
  constructor
  · apply (hw.mul hre r.mesh r.field).scalar.congr r.mesh
    exact .of_forall fun p => .of_forall fun σ => by simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using congrArg Complex.re (heq p σ).symm
  · apply (hw.mul him r.mesh r.field).scalar.congr r.mesh
    exact .of_forall fun p => .of_forall fun σ => by simpa only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] using congrArg Complex.im (heq p σ).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp.Inner.Magnetic
end
