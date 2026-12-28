module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Sequence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Dipole

/-! A true unit observation of the open shell can be tested
against the same clipped inner dipoles on every realizing
sequence, preserving both normalization and saturation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open Collision (HasProducts)
open QFTInfra.Foundation
open scoped InnerProductSpace Topology BoundedContinuousFunction

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {hS : IsRawField S} {u : ℕ → ℕ} {hu : ∀ i, 0 < u i} {a ε : ℝ}

variable {v : Magnetic Q} {X : ℕ → Pulse} {hQ : HasProducts Q}

theorem layout (hv : Germ 1 v) (hn : ‖v‖ = 1) (hx : Shrinks X)
    (hm : Tendsto (fun m => ⟪(X m).value hQ,v⟫_ℝ) atTop (𝓝 1)) :
    ∃ (T : Template) (n : ℕ → ℕ), (∀ m, T.inner m = (X m).trim (n m)) ∧
      (∀ m, (X m).Close hQ (n m) (1/(m+1:ℝ))) ∧
      Tendsto (fun m => probe Q (T.outer m)) atTop (𝓝 v) ∧
      Tendsto (fun m => ⟪probe Q (T.inner m),probe Q (T.outer m)⟫_ℝ) atTop (𝓝 1) := by
  choose n hc using fun m => (X m).cut hQ (show (0:ℝ) < 1/(m+1:ℝ) by positivity)
  let I m := (X m).trim (n m)
  have hi : Tendsto (fun m => ⟪probe Q (I m),v⟫_ℝ - ⟪(X m).value hQ,v⟫_ℝ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun m => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [← inner_sub_left,Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hn,mul_one,norm_sub_rev]
    exact (hc m).1.le
  have hi' : Tendsto (fun m => ⟪probe Q (I m),v⟫_ℝ) atTop (𝓝 1) := by
    simpa only [zero_add,sub_add_cancel] using hi.add hm
  obtain ⟨L,hL,hl,hg⟩ := hv.sequence hi'
  refine ⟨⟨L,I,?_⟩,n,fun _ => rfl,hc,hl,hg⟩
  intro δ hδ
  filter_upwards [hx δ hδ] with m h
  obtain ⟨b,hb,hb',hs⟩ := h
  exact ⟨hL m,b,hb,hb',(X m).annular hs (n m)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ
end
