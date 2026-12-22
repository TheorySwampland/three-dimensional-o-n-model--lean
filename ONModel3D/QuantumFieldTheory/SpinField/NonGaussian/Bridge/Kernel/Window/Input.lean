module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Window.Gram

/-! Only scalar products of the three vectors exposed at a single site
are needed in the window argument. This formulation also accepts an
integral of squared real linear forms without constructing an L² space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Window

/-- The common three-vector Gram condition of `switch/background.md`.
The diagonal entry for the vacuum vector is one, and `S` records the
mixed product between the two vectors carrying the marked ends. -/
def Gram (a b L M S : ℝ) : Prop :=
  ∃ U V R T : ℝ, U ≤ a^2 ∧ V ≤ b^2 ∧ a-L ≤ R ∧ b-M ≤ T ∧
    ∀ r s t : ℝ, 0 ≤ r^2*U + s^2*V + t^2 + 2*r*s*S + 2*r*t*R + 2*s*t*T

theorem Gram.joint {a b L M S : ℝ} (h : Gram a b L M S)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hL : 0 ≤ L) (hM : 0 ≤ M) (hS : 0 ≤ S) :
    a*b - S ≤ 2 * (b*L + a*M) := by
  obtain ⟨U,V,R,T,hU,hV,hR,hT,hq⟩ := h
  apply joint_le_of_quadratic ha hb hL hM hS hU hV hR hT
  linarith only [hq b a (-2*a*b)]

variable {I : Type} {K : I → I → ℝ} {B : I → I → ℝ} {i j : I}

/-- Each pair of distinct marks uses just one exposed site, `y`.
The two losses are the single visits to `y` on the two shorter bridges. -/
def Exposed (K : I → I → ℝ) (i j : I) (B : I → I → ℝ) : Prop :=
  ∀ x y, x ≠ y →
    Gram (K i x) (K x j) (K i y * K y x) (K x y * K y j) (K i x * K x j - B x y)

/-- Both possible orders are kept. The diagonal case uses a single visit. -/
theorem Exposed.two (hg : Exposed K i j B) (hk : ∀ a b, 0 ≤ K a b)
    (hd : ∀ a, K a a = 1) (hb : ∀ x y, B x y ≤ K i x * K x j) (x y : I) :
    B x y ≤ 2 * (K i x * K x y * K y j + K i y * K y x * K x j) := by
  by_cases h : x = y
  · subst y
    rw [hd,mul_one]
    linarith only [hb x x,mul_nonneg (hk i x) (hk x j)]
  have he := (hg x y h).joint (hk _ _) (hk _ _) (mul_nonneg (hk _ _) (hk _ _))
    (mul_nonneg (hk _ _) (hk _ _)) (sub_nonneg.mpr (hb x y))
  rw [sub_sub_cancel] at he
  exact he.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Window
end
