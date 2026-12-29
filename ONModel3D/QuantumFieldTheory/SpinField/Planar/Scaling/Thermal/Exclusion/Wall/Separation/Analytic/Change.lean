module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Uniform

/-! Changing a single center by a vanishing physical displacement
costs the step size times one bounded angular pairing. The bound
also holds at the intermediate configurations of a longer move. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Walk

open Filter
open scoped Topology
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report renaming Test → TestBound

variable {ι κ : Type*} {l : Filter ι} {f : Filter κ} {N : ι → ℕ} {a : κ → ℝ} {r : ℝ}
    {m : ℕ} {W : ι → Stress.Fixed.Observable} {X : ι → Fin m → Stress.Fixed.Observable}
    {x b : κ × ι → Fin m → Site} {u : κ × ι → Site}

theorem shifted_price (ht : Current.BoundedTwist) (hn : Tendsto N l atTop)
    (hs : Tendsto a f (𝓝 0)) (ha : ∀ᶠ j in f, 0 < a j)
    (hX : ∀ k, Priced l N (fun i => X i k))
    (hu : ∀ᶠ z in f.curry l, u z ∈ QFTModel.ONModel3D.box ⌊a z.1*N z.2⌋₊)
    (i k : Fin m) :
    Priced (f.curry l) (fun z => N z.2) (fun z => letter (X z.2) i (u z) (a z.1)⁻¹ k) := by
  by_cases he : k = i
  · subst k
    obtain ⟨p,C,hc,hp⟩ := hX i
    obtain ⟨B,hB,hb⟩ := hp.quotient ht hn hc hs ha 1
      (fun j t => [u (j,t)]) (by
        filter_upwards [eventually_curry_iff.mp hu] with j hj
        filter_upwards [hj] with t ht'
        simpa using ht')
    refine ⟨p+1,B,hB,?_⟩
    simpa only [letter,Function.update_self,pow_one,jumps] using hb
  simp only [letter,Function.update_of_ne he]
  exact (hX k).extend f

theorem change_one (ht : Current.BoundedTwist) (hn : Tendsto N l atTop)
    (hw : ∀ i, TestBound (W i) 1) (hr : 0 < r) (hr' : r ≤ 1)
    (hX : ∀ k, Priced l N (fun i => X i k))
    (hc : ∀ᶠ z in f.curry l, Clear (N z.2) r (W z.2) (b z))
    (hx : ∀ᶠ z in f.curry l, ∀ k, dist (x z k) (b z k) ≤ r*N z.2)
    (hs : Tendsto a f (𝓝 0)) (ha : ∀ᶠ j in f, 0 < a j)
    (hu : ∀ᶠ z in f.curry l, u z ∈ QFTModel.ONModel3D.box ⌊a z.1*N z.2⌋₊)
    (i : Fin m) :
    Tendsto (fun z => value (W z.2) (Function.update (x z) i (x z i+u z)) (X z.2) -
      value (W z.2) (x z) (X z.2)) (f.curry l) (𝓝 0) := by
  have hfst : Tendsto Prod.fst (f.curry l) f := tendsto_fst.mono_left curry_le_prod
  have hsnd : Tendsto Prod.snd (f.curry l) l := tendsto_snd.mono_left curry_le_prod
  have hN : Tendsto (fun z : κ × ι => N z.2) (f.curry l) atTop := hn.comp hsnd
  obtain ⟨B,_,hb⟩ := uniform ht hN (W := fun z => W z.2) (fun z => hw z.2)
    (X := fun z : κ × ι => letter (X z.2) i (u z) (a z.1)⁻¹)
    (shifted_price ht hn hs ha hX hu i) hr hr'
  obtain ⟨_,_,hq⟩ := costs hX hr hr'
  have hlim := (hs.comp hfst).mul_const B
  rw [zero_mul] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hc,hx,hb,hfst.eventually ha,hsnd.eventually hq] with z h₁ h₂ h₃ h₄ h₅
  have hW : IsBoundedObservable (W z.2) := ⟨(hw _).1,1,(hw _).2⟩
  have hp := h₃ (b z) (x z) h₁ h₂
  rw [← shifted_value hW (fun k => (h₅ k).1),abs_mul,abs_inv,abs_of_pos h₄,
    inv_mul_le_iff₀ h₄] at hp
  rw [Real.norm_eq_abs]
  exact hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Walk
