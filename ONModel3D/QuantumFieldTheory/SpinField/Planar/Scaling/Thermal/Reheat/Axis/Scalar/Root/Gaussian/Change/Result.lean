module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Change.Settled
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Change.Displace
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Change.Split
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror.Result
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror.Odd
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror.Wall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The change between any two adjacent nets is predicted at an outer wall
with more than three powers. The odd gain and the return to a closed wall
are combined with the estimate of the part without displacement. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root
open Contact (innerRadius)
open Mirror (OddGain WallTransfer)
open Shell (mirror)
open scoped Topology

variable (d : Design) {S : LatticeFamily} {K : Set (FieldLaw 2)}

/-- The bounds of the change between adjacent nets at every outer wall in
the unit of the given mesh. -/
def Changes (S : LatticeFamily) (K : Set (FieldLaw 2)) (U q γ : ℝ) : Prop :=
  ∀ᶠ j in atTop, ∀ Q ∈ K, ∀ (b : ℕ → Length.Band) (a z : ℕ → Spacing),
    Realization S b a z Q → ∀ᶠ k in atTop, ∀ (s : ℕ → ℝ) (n m : ℕ),
      Adjacent s n m → s n = fraction j → meshRadius (a k) ≤ n → n ≤ 2 * meshRadius (a k) →
      ∀ c, ∀ l : ℕ, 2 * d.breadth s m ≤ l → l ≤ innerRadius (a k) 1 →
        Volume.prediction (b k) (d.scalar (b k) m (s m) c - d.scalar (b k) n (s n) c) l ≤
          U * ((Mesh.length s m)⁻¹ ^ 3 * Mesh.depth d.A (s m)^q) *
            ((d.breadth s m:ℝ)/l)^(3+γ)

variable {v : ℕ → ℝ} {u p : ℕ}

private theorem breadth_real (h : Adjacent v u p) :
    204 * 6 * Mesh.length v p ≤ d.breadth v p := by
  have hl : 0 ≤ Mesh.length v p := mul_nonneg (Nat.cast_nonneg _) h.fine.le
  have ht := Mesh.depth_one d.hA h.fine (h.decrease.trans h.coarse)
  have hc := Nat.le_ceil (204 * Mesh.length v p * Mesh.depth d.A (v p))
  have he : (d.breadth v p : ℝ) =
      6 * (⌈204 * Mesh.length v p * Mesh.depth d.A (v p)⌉₊ : ℝ) := by
    rw [breadth,Nat.cast_mul]
    rfl
  rw [he]
  nlinarith only [hc,hl,mul_le_mul_of_nonneg_left ht hl]

private theorem breadth_large (h : Adjacent v u p) : Mesh.length v p ≤ d.breadth v p := by
  have hl : 0 ≤ Mesh.length v p := mul_nonneg (Nat.cast_nonneg _) h.fine.le
  linarith only [d.breadth_real h,hl]

private theorem breadth_fraction {a : Spacing} {j n : ℕ} (h : Adjacent v u p)
    (hv : v u = fraction j) (hu : meshRadius a ≤ u) (hn : 0 < n) (hn' : n ≤ innerRadius a 1) :
    fraction j ≤ (d.breadth v p:ℝ) / n := by
  have h₀ : n ≤ meshRadius a := by
    have ht : 1 / (8 * a.val) ≤ a.val⁻¹ := by
      rw [← one_div]
      exact one_div_le_one_div_of_le a.property (le_mul_of_one_le_left a.property.le
        (by norm_num))
    exact hn'.trans ((Nat.floor_mono ht).trans (le_max_right _ _))
  have h₁ : (n:ℝ) ≤ u := Nat.cast_le.mpr (h₀.trans hu)
  have h₂ : Mesh.length v u ≤ 2 * Mesh.length v p := h.length_left
  have h₃ : (n:ℝ) * fraction j ≤ Mesh.length v u := by
    rw [Mesh.length,hv]
    exact mul_le_mul_of_nonneg_right h₁ (fraction_pos j).le
  have hl : 0 ≤ Mesh.length v p := mul_nonneg (Nat.cast_nonneg _) h.fine.le
  rw [le_div_iff₀ (Nat.cast_pos.mpr hn),mul_comm]
  linarith only [d.breadth_real h,h₂,h₃,hl]

theorem changes {R k : ℕ} {θ ε C H q γ : ℝ} (ho : OddGain R k θ ε C) (hθ : 0 < θ)
    (hε : 0 < ε) (hC : 0 ≤ C) (hw : WallTransfer) (hu : d.Settled S K H q γ)
    (hH : 0 ≤ H) (hγ : 0 < γ) :
    ∃ U q' γ' : ℝ, 0 ≤ U ∧ 0 ≤ q' ∧ 0 < γ' ∧ d.Changes S K U q' γ' := by
  obtain ⟨γ₁,G,hγ₁,hG,hmir⟩ := Mirror.linked d ho hε hC
  obtain ⟨R₁,θ₁,C₁,hθ₁,hC₁,hwall⟩ := hw (3+γ₁) (by positivity)
  obtain ⟨D,hD,hnest⟩ := Volume.prediction_nested Current.bounded_twist
  obtain ⟨P,hP,hraw⟩ := d.scalar_prediction
  have hD₀ := zero_le_one.trans hD
  let κ := 4+k
  let B := P + D*H
  let U := D*H + (C₁ * ((κ:ℝ)^(3+γ₁) * B + G) + B * (2*κ)^(3+γ₁))
  refine ⟨U,max q 27,min γ₁ γ,by unfold U B; positivity,
    le_max_of_le_right (by norm_num),lt_min hγ₁ hγ,?_⟩
  filter_upwards [hu] with j hj
  intro Q hQ b a z h
  have hm : ∀ᶠ i in atTop, (a i).val⁻¹ * m (b i) ≤ min θ θ₁ :=
    h.mass.eventually_le_const (lt_min hθ hθ₁)
  have hlarge : Tendsto (fun i => (meshRadius (a i) : ℝ) * fraction j) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (meshRadius_tendsto h.fine)).atTop_mul_const (fraction_pos j)
  filter_upwards [hj Q hQ b a z h,hm,
    hlarge.eventually_ge_atTop (8*d.k + 8 + 6*(R+R₁:ℕ):ℝ)] with i hi hmi hlarge
  intro v u p hv hvu hu₁ hu₂ c n hn hn'
  have hlen : (meshRadius (a i) : ℝ) * fraction j ≤ Mesh.length v u := by
    rw [Mesh.length,hvu]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu₁) (fraction_pos j).le
  have hlen' := hv.length_left
  have hR₀ : (0:ℝ) ≤ (R+R₁:ℕ) := Nat.cast_nonneg _
  have hk₀ : (0:ℝ) ≤ d.k := Nat.cast_nonneg _
  have h₀ : 4 ≤ Mesh.length v u := by linarith only [hlarge,hlen,hR₀,hk₀]
  have h₁ : 4 ≤ Mesh.length v p := by linarith only [hlarge,hlen,hlen',hR₀,hk₀]
  obtain ⟨N,hN⟩ := Link.exists_of_large d hv (by linarith only [hlarge,hlen,hR₀,hk₀])
    (by linarith only [hlarge,hlen,hlen',hR₀,hk₀])
  let r := 2*N.reach
  let e := d.breadth v p
  let V := d.increment N (b i) c
  let Y := shiftSum r V - total r V
  let T := d.turnover N (b i) v u p c + total r V
  let L := (Mesh.length v p)⁻¹ ^ 3 * Mesh.depth d.A (v p)^(max q 27)
  have hs := hN.length_pos
  have ht := hN.depth_one
  have ht₀ := zero_lt_one.trans_le ht
  have hL : 0 < L := by unfold L; positivity
  have he : e = 3*r := hN.breadth_eq
  have hr : 1 ≤ r := by have := hN.reach_pos; unfold r; omega
  have hRe : R + R₁ ≤ r := by
    have h₂ := (show 3*(R+R₁:ℕ) ≤ Mesh.length v p by
      linarith only [hlarge,hlen,hlen',hk₀]).trans (d.breadth_large hv)
    have h₃ : 3*(R+R₁) ≤ e := by exact_mod_cast h₂
    omega
  have hn₀ : 0 < n := by omega
  have hnm : (n:ℝ) * m (b i) ≤ min θ θ₁ := by
    refine (mul_le_mul_of_nonneg_right ?_ (m_nonneg (Length.in_band (b i).property))).trans hmi
    refine (Nat.cast_le.mpr hn').trans ((Nat.floor_le
      (div_nonneg zero_le_one (mul_nonneg (by norm_num) (a i).property.le))).trans ?_)
    rw [← one_div]
    exact one_div_le_one_div_of_le (a i).property
      (le_mul_of_one_le_left (a i).property.le (by norm_num))
  obtain ⟨hsplit,hcY,hdY,hcT,hdT⟩ := hN.displaced (b i) c
  have hpow {x : ℝ} (hx : x ≤ max q 27) : Mesh.depth d.A (v p)^x ≤ Mesh.depth d.A
      (v p)^(max q 27) :=
    Real.rpow_le_rpow_of_exponent_le ht hx
  have h27 : Mesh.depth d.A (v p)^(27:ℕ) ≤ Mesh.depth d.A (v p)^(max q 27) := by
    rw [← Real.rpow_natCast]
    exact hpow (by exact_mod_cast le_max_right q 27)
  have h24 : Mesh.depth d.A (v p)^(24:ℕ) ≤ Mesh.depth d.A (v p)^(max q 27) :=
    (pow_le_pow_right₀ ht (by decide)).trans h27
  have hs₃ : 0 ≤ (Mesh.length v p)⁻¹ ^ 3 := by positivity
  have hf := fraction_pos j
  have hTfirst (l : ℕ) (hl : e ≤ l) :
      Volume.prediction (b i) T l ≤ D*H*L * fraction j^(3+γ) := by
    refine (hnest (b i) (by omega : 1 ≤ e) hl hcT (hdT.mono (Finset.coe_subset.mpr
      (Cut.box_subset (by omega))))).trans ?_
    refine (mul_le_mul_of_nonneg_left ((hi v u p hv hvu hu₁ hu₂ N hN c).trans
        (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpow (le_max_left _ _)) hs₃) hH)
      (Real.rpow_nonneg hf.le _))) hD₀).trans_eq ?_
    unfold L
    ring
  have hTl (l : ℕ) (hl : e ≤ l) : Volume.prediction (b i) T l ≤ D*H*L :=
    (hTfirst l hl).trans (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one hf.le (fraction_le j) (by positivity)))
  have hYl (l : ℕ) (hl : 3*r ≤ l) : Volume.prediction (b i) Y l ≤ B*L := by
    have hl' : e ≤ l := he.le.trans hl
    have hY : Y = (d.scalar (b i) p (v p) c - d.scalar (b i) u (v u) c) - T := by
      rw [hsplit]
      exact (add_sub_cancel_left _ _).symm
    have hx := (hraw (b i) v u p l c hv h₀ h₁ hl').trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h24 hs₃) hP)
    rw [hY]
    refine (Volume.prediction_sub_le (b i) l ((d.scalar_support hv _ c).1.1.sub
      (d.scalar_support hv _ c).2.1) hcT).trans ((add_le_add hx (hTl l hl')).trans_eq ?_)
    unfold B L
    ring
  have hYn := wall hwall (by positivity) hC₁ (by unfold B; positivity : 0 ≤ B*L)
    (by positivity : 0 ≤ G*L) hr (by omega) (by unfold κ; omega : 3 ≤ κ) hcY hdY (by omega)
    (hnm.trans (min_le_right _ _)) hYl fun l h₂ h₃ => by
      have h₄ : 8*r ≤ 2*(κ*r) := by unfold κ; nlinarith only [Nat.zero_le (k*r)]
      have h₅ : k*(2*N.reach) ≤ κ*r := Nat.mul_le_mul_right r (by unfold κ; omega)
      refine (hmir hN (b i) c l (by omega) (h₄.trans h₂) (by omega)
        ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₃)
          (m_nonneg (Length.in_band (b i).property))).trans (hnm.trans (min_le_left _ _)))).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h27 hs₃) hG.le) (Real.rpow_nonneg (by positivity) _)
  have hn₁ : 0 < (n:ℝ) := Nat.cast_pos.mpr hn₀
  have hr₀ : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  let x := (e:ℝ)/n
  have hx : 0 < x := div_pos (Nat.cast_pos.mpr (by omega)) hn₁
  have hx' : x ≤ 1 := (div_le_one hn₁).mpr (Nat.cast_le.mpr (by omega))
  have hrx : (r:ℝ)/n ≤ x := div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hn₁.le
  have hfx := d.breadth_fraction hv hvu hu₁ hn₀ hn'
  have he₁ := Real.rpow_le_rpow_of_exponent_ge hx hx'
    (show 3 + min γ₁ γ ≤ 3+γ₁ from add_le_add_right (min_le_left _ _) _)
  have he₂ := Real.rpow_le_rpow_of_exponent_ge hx hx'
    (show 3 + min γ₁ γ ≤ 3+γ from add_le_add_right (min_le_right _ _) _)
  have hT' : Volume.prediction (b i) T n ≤ D*H*L * x^(3+min γ₁ γ) :=
    (hTfirst n (by omega)).trans (mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow hf.le hfx (by positivity)).trans he₂) (by positivity))
  have hY' : Volume.prediction (b i) Y n ≤
      (C₁ * ((κ:ℝ)^(3+γ₁) * B + G) + B * (2*κ)^(3+γ₁)) * L * x^(3+min γ₁ γ) := by
    refine hYn.trans ((mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow (by positivity) hrx (by positivity)).trans he₁)
      (by unfold B; positivity)).trans_eq ?_)
    ring
  rw [hsplit]
  refine (Volume.prediction_add_le (b i) n hcT hcY).trans ((add_le_add hT' hY').trans_eq ?_)
  change _ = U * L * x^(3+min γ₁ γ)
  unfold U
  ring

theorem changes_of_settled {H q γ : ℝ} (hu : d.Settled S K H q γ) (hH : 0 ≤ H) (hγ : 0 < γ) :
    ∃ U q' γ' : ℝ, 0 ≤ U ∧ 0 ≤ q' ∧ 0 < γ' ∧ d.Changes S K U q' γ' := by
  obtain ⟨R,θ,ε,C,hθ,hε,_,hC,ho⟩ := Mirror.oddGain
  exact d.changes ho hθ hε hC.le Mirror.wallTransfer hu hH hγ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design
