module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Cell.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Operation

/-! Carry an integrable spatial budget for uncentered finite observations at every time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical

namespace Cell
open Actual.Update.Power (Pair Bound extract update)
open Actual.Jet (Panel Tame discount_power)
open Actual.Update.Ring (Step input input_le input_two)
open Meet.Green (discount discount_pos)
open scoped Topology

local notation "Ω" => SpinConfiguration 2
variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] {l : Filter ℕ} {R S : ℕ → ℕ}
    {p q : ℕ → ℕ → Letters A} {U V : Panel A X S}
    {m : ℕ} {K : Channel (width m) A} {ν : ProbabilityMeasure Ω} {η κ : ℝ}
    {hc : Meet.Mixing.Interior K} {n d : ℕ}

theorem tame (hu : Tame l R p q U) (hv : Tame l R p q V)
    (he : Screen ν η)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (p s i) (q s i) η)
    (hp : ∀ s i S x, 0 < entries (p s i) S x) (hq : ∀ s i S x, 0 < entries (q s i) S x)
    (d : ℕ) :
    Tame l R q p (fun s x i =>
      track (S s) (diagonal hc (hp s i) d (U s x i).1 (V s x i).1)) := by
  obtain ⟨_,_,_,gu⟩ := hu
  obtain ⟨_,_,_,gv⟩ := hv
  refine ⟨2,0,le_rfl,fun j hj => ?_⟩
  have hi : 2 ≤ input d j := (input_two d (by omega : 0 < j)).trans (input_le _ _)
  obtain ⟨b,hb,h₁⟩ := gu (input d j) hi
  obtain ⟨c,hc',h₂⟩ := gv (input d j) hi
  obtain ⟨e,he₀,B,hB,h₃⟩ := priced he m d j (by omega) (lt_min hb hc')
  refine ⟨e,he₀,fun γ hγ => ?_⟩
  let t := γ/((d+1:ℕ):ℝ)
  have ht₀ : 0 < t := by unfold t; positivity
  obtain ⟨C,hC,hu⟩ := h₁ t ht₀
  obtain ⟨D,hD,hv⟩ := h₂ t ht₀
  refine ⟨B*(C+D)^(d+1),by positivity,?_⟩
  filter_upwards [hu,hv,ht] with s hu hv ht x hx i hi
  have h₀ := (discount_pos t ((i:ℤ)-R s)).le
  have hfu := (hu x hx i hi).field.mono le_rfl (min_le_left b c)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD.le) h₀)
  have hfv := (hv x hx i hi).field.mono le_rfl (min_le_right b c)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) h₀)
  have hh := h₃ hc (hp s i) (hq s i) (v := (U s x i,V s x i))
    (ht i hi) (mul_pos (add_pos hC hD) (discount_pos _ _)) hfu hfv
  unfold t at hh
  rw [mul_pow,discount_power (Nat.succ_pos _),← mul_assoc] at hh
  refine ⟨hh,⟨rfl,fun n _ f => ?_⟩⟩
  change |(0:ℝ)| ≤ _
  rw [abs_zero]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (discount_pos _ _).le)
    (by positivity)) (Reverse.normAt_nonneg _ _ _)

end Cell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
