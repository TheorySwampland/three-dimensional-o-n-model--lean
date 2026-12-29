module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Shear.Central
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Shear.Realize
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn.Frame
import Mathlib.Tactic.Ring

/-! Parameters add and scale up to central discrepancies in the shear implementations. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Shear

open UniqueCFT.Geometry.Wedge UniqueCFT.Modular.Inclusion
open scoped commutatorElement

private theorem shear_comp (b c : ℝ) :
    weylMove 0 b ∘ weylMove 0 c = weylMove 0 (b + c) := by
  funext x
  rw [Function.comp_apply, weylMove_product]
  simp [nullMove]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {P : ℝ → Motion H}

local notation "B" => fun r => boostAt G.vacuum (G.net.cut 0) r

private theorem scaled (hb : ∀ r > 0, Implements G T (boost r) (B r))
    (hp : ∀ b, Implements G T (weylMove 0 b) (P b)) {r : ℝ} (hr : 0 < r) (b : ℝ) :
    Implements G T (weylMove 0 (r * b)) (B r * P b * (B r)⁻¹) := by
  have hright : Function.RightInverse (boost r⁻¹) (boost r) :=
    fun p => by simpa only [inv_inv] using boost_inv (inv_pos.mpr hr) p
  have hinv := (hb r hr).inv (fun _ => Turn.isOpen_boost_image (inv_pos.mpr hr)) (boost_inv hr) hright
  have he : (boost r ∘ weylMove 0 b) ∘ boost r⁻¹ = weylMove 0 (r * b) := by
    funext p
    change boost r (weylMove 0 b (boost r⁻¹ p)) = _
    rw [boost_weyl hr, hright]
  rw [← he]
  exact ((hb r hr).mul (hp b)).mul hinv

theorem compare (hb : ∀ r > 0, Implements G T (boost r) (B r))
    (hp : ∀ b, Implements G T (weylMove 0 b) (P b))
    (hc : ∀ b Z, Implements G T id Z → Commute Z (P b)) :
    (∀ b c, Central B P ((P (b + c))⁻¹ * (P b * P c))) ∧
      (∀ r > 0, ∀ b, Central B P ((P (r * b))⁻¹ * (B r * P b * (B r)⁻¹))) := by
  have hcentral {Z : Motion H} (hZ : Implements G T id Z) : Central B P Z :=
    ⟨fun r _ => hZ.trivial r, fun b => hc b Z hZ⟩
  constructor
  · intro b c
    have hadd : Implements G T (weylMove 0 (b + c)) (P b * P c) := by
      rw [← shear_comp]
      exact (hp b).mul (hp c)
    exact hcentral (hadd.same (hp (b + c)))
  · intro r hr b
    exact hcentral ((scaled hb hp hr b).same (hp (r * b)))

theorem corrected (hb : ∀ r > 0, Implements G T (boost r) (B r))
    (hp : ∀ b, Implements G T (weylMove 0 b) (P b)) (b : ℝ) :
    Implements G T (weylMove 0 b) ⁅B 2, P b⁆ := by
  have hleft : Function.LeftInverse (weylMove 0 (-b)) (weylMove 0 b) :=
    fun p => by simpa only [neg_zero, neg_neg] using weylMove_inv 0 (-b) p
  have hright : Function.RightInverse (weylMove 0 (-b)) (weylMove 0 b) :=
    fun p => by simpa only [neg_zero] using weylMove_inv 0 b p
  have hinv := (hp b).inv (hp (-b)).open_map hleft hright
  have he : weylMove 0 (2 * b) ∘ weylMove 0 (-b) = weylMove 0 b := by
    rw [shear_comp, show 2 * b + -b = b by ring]
  rw [commutatorElement_def, ← he]
  exact (scaled hb hp zero_lt_two b).mul hinv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Shear
end
