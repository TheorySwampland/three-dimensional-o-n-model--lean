module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Approximate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Charged
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Limit.Canon
import Mathlib.Tactic.Positivity

/-! The finite stationary update gives the exact charge for the
same potential on both sides. The only freedom in each finite
source is an additive constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Finset MeasureTheory Reference Carrier
open Meet.Reading (Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Balance (NormLE FixedOn)
open Tier (Slim lo)
open Real (exp)
open scoped Classical

namespace Passage

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {V : Hilbert p} {k m : ℕ} {d D : ℝ}

variable [Nonempty A] {K : Channel (width m) A}
    {μ : Balance.Schedule} {r : Tier.Route A (Word A m)}

def Recurrent (μ : Balance.Schedule) (r : Tier.Route A (Word A m)) (hh : Homogeneous p)
    (hp : ∀ S x, 0 < entries p S x) (hs : K.push p = p) (k : ℕ) (d D : ℝ)
    (V : Hilbert p) : Prop :=
  ∀ n : ℕ, 16 ≤ n → ∃ c : ℝ, NormLE p k (D*exp (-(d*n)))
    (V - Carrier.advance hh hp hs V - (Hilbert.tests p).expand (box n)
      (fun y => Balance.source μ r p p hp hp n y + c))

theorem charged (m : ℕ) (hk : 1 ≤ k) (hd : 0 < d) (hD : 0 < D) :
    ∃ C > (0:ℝ), ∀ {A : Type} [Fintype A] [MeasurableSpace A]
      [MeasurableSingletonClass A] [Nonempty A] {K : Channel (width m) A}
      {p : Letters A} (hh : Homogeneous p) (hp : ∀ S x, 0 < entries p S x)
      (hs : K.push p = p) {μ : Balance.Schedule} {r : Tier.Route A (Word A m)}
      {V : Hilbert p}, Slim hp (2*k) d D V → Recurrent μ r hh hp hs k d D V →
      Balance.Charged μ r hh hh hp hp hs k (d/2) C (canon hp V) (canon hp V) := by
  let B := D + (box m).card*D
  let M := 2*exp (d*(16:ℕ))*B
  let C := max D (M*exp d*(1-exp (-(d/2)))⁻¹)
  have hC : D ≤ C := le_max_left _ _
  refine ⟨C,hD.trans_le hC,?_⟩
  intro A _ _ _ _ K p hh hp hs μ r V hv hr
  let U := V - Carrier.advance hh hp hs V
  have hV : NormLE p k D V := lp_exponent (by omega : k ≤ 2*k) hv.whole
  have hU : NormLE p k B U := hV.sub (advance_bound hh hp hs hk hV) hk
  have hB : D ≤ B := le_add_of_nonneg_right (by positivity)
  have hu : Slim hp k d M U := by
    refine steps_of_approximation hp hk hd hU 16 ?_
    intro n hn
    obtain ⟨c,hc⟩ := hr n hn
    exact ⟨_,Balance.fixed_expand hp _,hc.mono (mul_le_mul_of_nonneg_right hB (Real.exp_pos _).le)⟩
  refine ⟨U,(hu.decays hk hd).mono le_rfl le_rfl (le_max_right _ _),?_,?_⟩
  · have hsum := Contact.summed_canon hp hk (half_pos hd) (hv.decays (by omega) hd)
    rw [hsum,show V - (Carrier.advance hh hp hs V + U) = 0 by unfold U; abel]
    have hzero := Tier.constant_shifts (d := d/2) hh hk 0
    rw [zero_smul] at hzero
    exact hzero.mono le_rfl le_rfl (hD.le.trans hC)
  · intro n hn
    obtain ⟨c,hc⟩ := hr n hn
    refine ⟨c,hc.mono ?_⟩
    exact mul_le_mul hC (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (half_le_self hd.le) (Nat.cast_nonneg _))))
      (Real.exp_pos _).le (hD.le.trans hC)

end Passage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
