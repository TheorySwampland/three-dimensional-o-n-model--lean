module

public import ONModel3D.StatisticalMechanics.Cylinder.Characteristic.Bridge
public import ONModel3D.StatisticalMechanics.Cylinder.Characteristic.Tangent
import Mathlib.Tactic

/-! Exact characteristic function of the embedded Gaussian product law on the full reading space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Characteristic

open Finset MeasureTheory Filter
open Mehler (Label)
open Reading (Pair Full)
open scoped Topology Matrix InnerProductSpace BoundedContinuousFunction

variable {N : ℕ+} {S : Finset Label} {ρ : ℝ} {r R : ℕ}

open FixedCenter.Four

def harmonic (a b : Pair N) (p : Ratio.Space N) :=
  wave (Reading.flatten a ⬝ᵥ p.1 + Reading.flatten b ⬝ᵥ p.2)

theorem mode_integral (hr : 0 < r) (hR : 0 < R) (k : Label) (a b : Pair N) :
    (∫ p, harmonic a b p ∂Mehler.law (Mehler.Index N)
      (Mehler.half r k.val) (Mehler.half R k.val)) = decay (mode r R k a b) := by
  rw [mode_eq]
  exact bridge (Mehler.half_mem hr _) (Mehler.half_mem hR _) _ _

def product (c : Full N S) (p : Ratio.Block N S) :=
  ∏ k : ↥S, harmonic (c.2 k).1 (c.2 k).2 (p k)

theorem product_integral (hr : 0 < r) (hR : 0 < R) (c : Full N S) :
    (∫ p, product c p ∂Mixture.oscillators N S r R) =
      decay (∑ k : ↥S, mode r R k.val (c.2 k).1 (c.2 k).2) := by
  have : ∀ k : ↥S, IsProbabilityMeasure (Mehler.law (Mehler.Index N)
      (Mehler.half r k.val.val) (Mehler.half R k.val.val)) :=
    fun k => Mehler.law_probability _ (Mehler.half_mem hr _) (Mehler.half_mem hR _)
  unfold product Mixture.oscillators
  rw [integral_fintype_prod_eq_prod (fun k : ↥S => harmonic (c.2 k).1 (c.2 k).2), decay_sum]
  exact prod_congr rfl fun k _ => mode_integral hr hR k.val _ _

theorem test_embed (c : Full N S) (z : Truncation.Space N S) :
    test c (Observe.embed z) = wave (Reading.cut c.1 ⬝ᵥ z.1) * product c z.2 := by
  change wave (pairing c (Observe.embed z)) = _
  simp only [pairing, Observe.embed, inner_pack, pair_insert, wave_add, wave_sum,
    product, harmonic]

theorem model (hρ : 0 < ρ) (hr : 0 < r) (hR : 0 < R) (c : Full N S) :
    (∫ z, test c (Observe.embed z) ∂Mixture.model N S ρ r R) =
      (Real.exp (-variance ρ r R c / 2) : ℂ) := by
  have := Mixture.oscillators_probability N S hr hR
  change _ = decay (variance ρ r R c)
  simp only [test_embed]
  rw [Mixture.model, integral_prod_mul (fun z => wave (Reading.cut c.1 ⬝ᵥ z)) (product c),
    gaussian (ZeroMode.joint_pos hρ hr hR).le, product_integral hr hR,
    variance, tangent_norm, decay_add]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Characteristic
end
