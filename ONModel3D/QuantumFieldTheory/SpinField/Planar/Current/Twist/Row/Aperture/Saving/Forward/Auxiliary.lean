module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward.Read
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Blue

/-! The lower estimate for two auxiliary dipoles follows from Ginibre
and the crossed pairing bound in the same weakened graph. The three
layouts differ by which labels cancel before the exchange. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward

open NonGaussian Bridge Bridge.Arm
open StatisticalMechanics.PhaseDiagram XY

variable {I E : Type} [Fintype I] [Fintype E]
    (g : Bridge.Graph I E) {D : I → Prop} {p : I → ℝ} {a b c d : I}

local macro "charge_eq" : tactic =>
  `(tactic| (apply Additive.ofMul.injective
             simp only [ofMul_mul,ofMul_div,ofMul_pow,ofMul_one,ofMul_inv]
             abel))

theorem dipole (ha : p a = 1) (hb : p b = 1) :
    kernel g p (evaluation b / evaluation a) = response g p b a := by
  rw [response,hb,ha,Real.sqrt_one,one_mul,one_mul]
  rfl

theorem double_lower (p : I → ℝ) (a b c d : I) :
    kernel g p (evaluation b / evaluation a) * kernel g p (evaluation d / evaluation c) ≤
      kernel g p (labels [b,d] / labels [a,c]) +
        kernel g p (evaluation c / evaluation a) * kernel g p (evaluation b / evaluation d) := by
  let s := evaluation b / evaluation a
  let r := evaluation d / evaluation c
  have h := XY.Current.fourier_product_lower g.charge (g.weaken_nonneg p) s r
  rw [XY.Current.fourier_product] at h
  have hw := fourier_leg g (g.weaken_nonneg p) (s/r) 1 b [c] [a,d] (by
    simp only [s,r,labels_cons,labels_nil]
    charge_eq)
  have he : s/r * evaluation a / evaluation b = r⁻¹ := by unfold s; charge_eq
  have hf : s/r * evaluation d / evaluation b = evaluation c / evaluation a := by
    unfold s r; charge_eq
  have hs : s*r = labels [b,d] / labels [a,c] := by
    simp only [s,r,labels_cons,labels_nil]
    charge_eq
  simp only [XY.fourier_one,mul_one,legSum_cons,legSum_nil,add_zero,he,hf,
    XY.Current.fourier_inv,one_mul] at hw
  rw [hs] at h
  change kernel g p s * kernel g p r ≤ _
  unfold kernel
  unfold s r at *
  linarith only [h,hw]

def Lower (D : I → Prop) (A B : List I) (s : ℝ) :=
  ∀ p, Kept D 1 p → s ≤ kernel g p (labels A / labels B)

theorem single_lower {s : ℝ} (ha : ¬ D a) (hb : ¬ D b)
    (hl : ∀ p, Kept D 1 p → s ≤ response g p b a) : Lower g D [b] [a] s := by
  intro p hp
  rw [labels_cons,labels_cons,labels_nil,mul_one,mul_one,
    dipole g (hp.2.2 a ha) (hp.2.2 b hb)]
  exact hl p hp

theorem two_lower {s : ℝ} (hs : 0 < s)
    (h₁ : Lower g D [b] [a] s) (h₂ : Lower g D [d] [c] s)
    (hx : response g 1 c a ≤ s/2) (hy : response g 1 b d ≤ s/2) :
    Lower g D [b,d] [a,c] (s^2/2) := by
  intro p hp
  have hf := h₁ p hp
  have hg := h₂ p hp
  simp only [labels_cons,labels_nil,mul_one] at hf hg
  have ha : kernel g p (evaluation c / evaluation a) ≤ s/2 :=
    (mono g hp.2.1 _).trans ((dipole g (p := 1) rfl rfl).le.trans hx)
  have hb : kernel g p (evaluation b / evaluation d) ≤ s/2 :=
    (mono g hp.2.1 _).trans ((dipole g (p := 1) rfl rfl).le.trans hy)
  have h₃ := (mul_le_mul hf hg hs.le (nonneg g p _)).trans (double_lower g p a b c d)
  linarith only [h₃,mul_le_mul ha hb (nonneg g p _) (half_pos hs).le,sq_nonneg s]

omit [Fintype I] in
theorem ordinary_layout {U V : I × I} (ht : External D (ends U V))
    (ha : ¬ D a) (hb : ¬ D b) :
    Layout D (ends U V) [a] [b] (a::ends U V) [b] := by
  refine ⟨?_,ht,?_,?_,ht.cons ha⟩
  · simp only [Balanced,labels_cons,labels_nil]
    charge_eq
  · simp [External,ha]
  simp [External,hb]

omit [Fintype I] in
theorem one_layout {u v : I} (ha : ¬ D a) (hb : ¬ D b)
    (hu : ¬ D u) (hv : ¬ D v) :
    Layout D (ends (a,a) (u,v)) [b] [a] [a,b,u,v] [] := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [Balanced,ends,labels_cons,labels_nil]
    charge_eq
  all_goals simp [External,ends,ha,hb,hu,hv]

omit [Fintype I] in
theorem two_layout (ha : ¬ D a) (hb : ¬ D b) (hc : ¬ D c) (hd : ¬ D d) :
    Layout D (ends (a,a) (c,c)) [b,d] [a,c] [a,b,c,d] [] := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [Balanced,ends,labels_cons,labels_nil]
    charge_eq
  all_goals simp [External,ends,ha,hb,hc,hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward
end
