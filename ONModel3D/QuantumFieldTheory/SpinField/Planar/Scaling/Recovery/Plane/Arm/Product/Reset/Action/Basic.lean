module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Cut

/-! Operator actions on bounded measurable representatives give the
matrix elements of reset products on indicator vectors. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset.Table

open MeasureTheory Set
open scoped InnerProductSpace

variable {C A B : Type*} [MeasurableSpace C] [MeasurableSpace A] [MeasurableSpace B]
    (D : Table C A B)

local notation "Z" => C × A × B
local notation "H" => Lp ℂ 2 D.law

def Acts (T : H →L[ℂ] H) (F : (Z → ℂ) → Z → ℂ) : Prop :=
  ∀ (f : Z → ℂ), Measurable f → (∀ z, ‖f z‖ ≤ 1) →
    ∀ x : H, ⇑x =ᵐ[D.law] f → ⇑(T x) =ᵐ[D.law] F f

private theorem cut_one_ae (s : Set Z) (hs : MeasurableSet s) :
    ⇑(cut D.law s hs (Lp.const 2 D.law 1)) =ᵐ[D.law] s.indicator (fun _ => 1) := by
  filter_upwards [cut_ae D.law s hs (Lp.const 2 D.law 1),
    Lp.coeFn_const 2 D.law (1 : ℂ)] with z hz h₁
  rw [hz]
  by_cases hm : z ∈ s
  · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
    exact h₁
  · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm]

theorem product_integral (T V : H →L[ℂ] H) {F G : (Z → ℂ) → Z → ℂ}
    (hT : D.Acts T F) (hV : D.Acts V G)
    (hGm : ∀ {f : Z → ℂ}, Measurable f → Measurable (G f))
    (hGb : ∀ {f : Z → ℂ}, (∀ z, ‖f z‖ ≤ 1) → ∀ z, ‖G f z‖ ≤ 1)
    (f g h : Z → ℂ) (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (bf : ∀ z, ‖f z‖ ≤ 1) (bg : ∀ z, ‖g z‖ ≤ 1) (bh : ∀ z, ‖h z‖ ≤ 1)
    (s t : Set Z) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (∫ z in s, f z * F (fun w => g w * G (t.indicator h) w) z ∂D.law) =
      ⟪cut D.law s hs (Lp.const 2 D.law 1),
        (multiplier D.law f hf ⟨1, bf⟩ * T * multiplier D.law g hg ⟨1, bg⟩ * V *
          multiplier D.law h hh ⟨1, bh⟩) (cut D.law t ht (Lp.const 2 D.law 1))⟫_ℂ := by
  let e := cut D.law t ht (Lp.const 2 D.law 1)
  let Mf := multiplier D.law f hf ⟨1, bf⟩
  let Mg := multiplier D.law g hg ⟨1, bg⟩
  let Mh := multiplier D.law h hh ⟨1, bh⟩
  let p := t.indicator h
  let q (z : Z) := g z * G p z
  have he : ⇑(Mh e) =ᵐ[D.law] p := by
    filter_upwards [multiplier_ae D.law h hh ⟨1, bh⟩ e, D.cut_one_ae t ht] with z hM h₁
    rw [show Mh e z = h z * e z from hM, show e z = _ from h₁]
    by_cases hz : z ∈ t <;> simp [p, hz]
  have hpm : Measurable p := hh.indicator ht
  have hpb (z : Z) : ‖p z‖ ≤ 1 := (norm_indicator_le_norm_self h z).trans (bh z)
  have hmid : ⇑(V (Mh e)) =ᵐ[D.law] G p := hV p hpm hpb _ he
  have hq : ⇑(Mg (V (Mh e))) =ᵐ[D.law] q :=
    (multiplier_ae D.law g hg ⟨1, bg⟩ (V (Mh e))).trans
      (hmid.mono fun z => congrArg (g z * ·))
  have hqb (z : Z) : ‖q z‖ ≤ 1 := by
    change ‖g z * G p z‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (bg z)).trans (hGb hpb z)
  have htop : ⇑(T (Mg (V (Mh e)))) =ᵐ[D.law] F q := hT q (hg.mul (hGm hpm)) hqb _ hq
  have hout : ⇑(Mf (T (Mg (V (Mh e))))) =ᵐ[D.law] fun z => f z * F q z :=
    (multiplier_ae D.law f hf ⟨1, bf⟩ (T (Mg (V (Mh e))))).trans
      (htop.mono fun z => congrArg (f z * ·))
  change (∫ z in s, f z * F q z ∂D.law) =
    ⟪cut D.law s hs (Lp.const 2 D.law 1), Mf (T (Mg (V (Mh e))))⟫_ℂ
  rw [← integral_indicator hs, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [D.cut_one_ae s hs, hout] with z hz hw
  rw [hz, hw]
  by_cases hm : z ∈ s <;> simp [hm]

theorem left_integral (T V : H →L[ℂ] H) (hT : D.Acts T D.left) (hV : D.Acts V D.right)
    (f g h : Z → ℂ) (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (bf : ∀ z, ‖f z‖ ≤ 1) (bg : ∀ z, ‖g z‖ ≤ 1) (bh : ∀ z, ‖h z‖ ≤ 1)
    (s t : Set Z) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (∫ z in s, f z * D.left (fun w => g w * D.right (t.indicator h) w) z ∂D.law) =
      ⟪cut D.law s hs (Lp.const 2 D.law 1),
        (multiplier D.law f hf ⟨1, bf⟩ * T * multiplier D.law g hg ⟨1, bg⟩ * V *
          multiplier D.law h hh ⟨1, bh⟩) (cut D.law t ht (Lp.const 2 D.law 1))⟫_ℂ :=
  D.product_integral T V hT hV D.right_measurable D.right_le f g h hf hg hh bf bg bh s t hs ht

theorem right_integral (T V : H →L[ℂ] H) (hT : D.Acts T D.left) (hV : D.Acts V D.right)
    (f g h : Z → ℂ) (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (bf : ∀ z, ‖f z‖ ≤ 1) (bg : ∀ z, ‖g z‖ ≤ 1) (bh : ∀ z, ‖h z‖ ≤ 1)
    (s t : Set Z) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (∫ z in s, f z * D.right (fun w => g w * D.left (t.indicator h) w) z ∂D.law) =
      ⟪cut D.law s hs (Lp.const 2 D.law 1),
        (multiplier D.law f hf ⟨1, bf⟩ * V * multiplier D.law g hg ⟨1, bg⟩ * T *
          multiplier D.law h hh ⟨1, bh⟩) (cut D.law t ht (Lp.const 2 D.law 1))⟫_ℂ :=
  D.product_integral V T hV hT D.left_measurable D.left_le f g h hf hg hh bf bg bh s t hs ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset.Table
end
