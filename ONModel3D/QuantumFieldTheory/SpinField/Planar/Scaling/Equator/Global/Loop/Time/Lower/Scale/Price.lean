module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Platform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Rail

/-! Charge both rails with one rate using a vacuum-preserving switch on the relevant opens. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Scale

open Set Real
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Modular.Inclusion
open scoped Pointwise

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K : Kinematics G}

open UniqueCFT.Entropy UniqueCFT.Entropy.Pulse UniqueCFT.Entropy.Sweep
open UniqueCFT.Geometry.Pulse
open UniqueCFT.Modular.Table (translate_eq)
open PulseWord.Algebra

open Pulse.Capped Window.Pulse.Rail
open MeasureTheory
open scoped ENNReal

variable {D : CutData K.system} {a L ρ s C : ℝ}

theorem switched_price (p : PlatformData D G.vacuum) (i j : Rails a L) :
    chargeAt G.vacuum (G.net.alg i.lower) (G.net.alg j.lower)
      (join (G.net.alg j.upper) (G.net.alg (tails a L))) =
    chargeAt G.vacuum (G.net.alg i.swap.upper) (G.net.alg j.swap.upper)
      (join (G.net.alg j.swap.lower) (G.net.alg (tails a L))) := by
  obtain ⟨u,hu,hm⟩ := p.translate a
  let J := Pressure.Budget.reflection K
  have he (A B X : VonNeumannAlgebra H) :
      chargeAt G.vacuum (switched J u A) (switched J u B) (switched J u X) =
        chargeAt G.vacuum A B X := by
    have hv := J.J.charge_eq p.unit A B X
    rw [J.fixes] at hv
    exact (chargeAt_fixed u p.unit hu _ _ _).trans hv
  have hs {S : Set Point} (ho : IsOpen S) :
      switched J u (G.net.alg S) = G.net.alg (switchRails a '' S) :=
    switched_alg J u (fun T ht => (hm T ht).trans
      (translate_eq (N := G.net) D.covariant (a,0,a) T)) ho
  rw [← he (G.net.alg i.swap.upper),switched_join,hs i.swap.open_upper,hs j.swap.open_upper,
    hs j.swap.open_lower,hs (open_tails _ _),i.switch_upper,j.switch_upper,j.switch_lower,
    Pressure.Budget.switch_tail_image]

theorem priced (p : PlatformData D G.vacuum) (hC : 0 ≤ C)
    (d : Pressure.Budget.Rate G a ρ s C) (ha : a = 2)
    {i j : Pair L} (h : Clearance i j ρ s) :
    (railCharge G.vacuum (G.net.alg (tails a L))
      (G.net.alg (pair ha i).val.upper) (G.net.alg (pair ha j).val.upper)
      (G.net.alg (pair ha i).val.lower) (G.net.alg (pair ha j).val.lower)).toReal ≤
    C * area i j := by
  subst a
  have hswap : j.val.swap.g-i.val.swap.g = i.val.k-j.val.k := by
    funext x
    simp only [Pi.sub_apply,Rails.swap_g,Layer.lower,sub_sub_sub_cancel_left]
  have hij : i.val ≤ j.val := h.le
  have hl := d.upper p.unit hC (Rails.swap_mono hij) le_rfl j.property.swap le_rfl
    (by rw [hswap]; exact h.lower)
  change _ ≤ ENNReal.ofReal (C * ∫ x, (j.val.swap.g-i.val.swap.g) x) at hl
  rw [hswap,← switched_price p] at hl
  have hu := d.upper p.unit hC hij le_rfl j.property hij h.upper
  have h₁ : 0 ≤ C * ∫ x, j.val.g x - i.val.g x :=
    mul_nonneg hC (integral_nonneg (fun x => sub_nonneg.mpr (hij.1 x)))
  have h₂ : 0 ≤ C * ∫ x, i.val.k x - j.val.k x :=
    mul_nonneg hC (integral_nonneg (fun x => sub_nonneg.mpr (hij.2 x)))
  simp only [Pi.sub_apply] at hl
  have hc := add_le_add hu hl
  rw [← ENNReal.ofReal_add h₁ h₂] at hc
  rw [Window.Pulse.Rail.area,mul_add]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hc).trans_eq
    (ENNReal.toReal_ofReal (add_nonneg h₁ h₂))

theorem quote [TopologicalSpace.SeparableSpace H] (p : PlatformData D G.vacuum)
    (d : RailSchedule G.net G.vacuum 1) (v : Vacuum G.vacuum) (hC : 0 ≤ C)
    (hd : ∀ ρ s : ℝ, 0 < ρ → 0 < s →
      Pressure.Budget.Rate G (2*1) ρ s (C/(s*ρ))) :
    Quote d v (fun _ => C) where
  positive _ := hC
  bound hρ hs _ h :=
    priced p (div_nonneg hC (mul_pos hs hρ).le) (hd _ _ hρ hs) (mul_one 2) h

end Scale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
