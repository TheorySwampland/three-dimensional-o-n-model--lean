module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Margin

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection

open Critical Filter MeasureTheory
open Equator.Window.Prediction (gap)
open Recovery.Layer.Band.Tree (one)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A]

/-- The child sites at which some coefficient of the masked update is nonzero. -/
def active (ψ : RealTest) (f : I → RealTest) (g : J → RealTest) (m : ℕ) :
    Finset (↥(box m)) :=
  Finset.univ.filter fun j => ∃ d : Tag.Slot I J, Mask.coefficient m (Tag.menu ψ f) g d j.val ≠ 0

theorem mem_active {ψ : RealTest} {f : I → RealTest} {g : J → RealTest} {m : ℕ}
    {j : ↥(box m)} :
    j ∈ active ψ f g m ↔ ∃ d : Tag.Slot I J, Mask.coefficient m (Tag.menu ψ f) g d j.val ≠ 0 := by
  simp [active]

theorem inactive_coefficient {ψ : RealTest} {f : I → RealTest} {g : J → RealTest} {m : ℕ}
    {j : ↥(box m)} (hj : j ∉ active ψ f g m) (d : Tag.Slot I J) :
    Mask.coefficient m (Tag.menu ψ f) g d j.val = 0 := by
  by_contra hd
  exact hj (mem_active.mpr ⟨d,hd⟩)

theorem active_margin {ν : ProbabilityMeasure Ω} {ε d : ℝ} {q r : ℕ}
    [MeasurableSpace A] {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain} {ψ : RealTest}
    (h : Tag.Fits ν ε f R e d) (hψ : ∀ x, 1/4 ≤ ‖x‖ → ψ x = 0)
    (g : J → RealTest) (hg : ∀ j x, 3/8 < ‖x‖ → g j x = 0) :
    ∀ᶠ m : ℕ in atTop, ∀ j ∈ active ψ f g m, gap 0 j.val + 1 ≤ m := by
  obtain ⟨N, hN, hm⟩ := Gain.margin h hψ
  filter_upwards [hm g hg, eventually_ge_atTop (100*N)] with m hmargin hlarge j hj
  obtain ⟨a,ha⟩ := mem_active.mp hj
  have hdiv : 100 ≤ width m / N :=
    (Nat.le_div_iff_mul_le (by omega : 0 < N)).mpr
      (hlarge.trans (show m ≤ width m by unfold width; omega))
  have hstep : 1 ≤ (width m/N+1)/100 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < (100 : ℕ))).mpr (by omega)
  exact (Nat.add_le_add_left hstep _).trans (hmargin a j.val ha)

theorem update_agree (ψ : RealTest) (f : I → RealTest) (R : Tag.Vector I → Law A)
    (e : Tag.Gain) (freq : ℝ) (g : J → RealTest) {m : ℕ} (z t : ℝ)
    (i : Site) (w v : Word (A × Tag.Bits) m)
    (h : ∀ j ∈ active ψ f g m, w j = v j) :
    Mask.update ψ f R e freq g m z t i w = Mask.update ψ f R e freq g m z t i v := by
  unfold Mask.update Draw.step Draw.signals Draw.reading Draw.sample
  refine congrArg _ (funext fun d => Finset.sum_congr rfl fun j _ => ?_)
  by_cases hj : j ∈ active ψ f g m
  · rw [h j hj]
  · simp only [inactive_coefficient hj d, zero_mul]

theorem factor_constant (ψ : RealTest) (f : I → RealTest) (R : Tag.Vector I → Law A)
    (e : Tag.Gain) (freq : ℝ) (g : J → RealTest) {m l : ℕ} (z t : ℝ)
    {j : ↥(box m)} (hj : j ∉ active ψ f g m) (P : Sensor (A × Tag.Bits) 0 l)
    (b a : A × Tag.Bits) (σ : Ω) :
    let K := Mask.update ψ f R e freq g m z t
    factor K P j b a σ = ((one P m K).output.read σ 0).mass a := by
  intro K
  change (Law.array (Noise.laws P m 0 σ)).mean
      (fun y => (K 0 (Function.update y j b)).mass a) =
    (Law.array (Noise.laws P m 0 σ)).mean (fun y => (K 0 y).mass a)
  apply congrArg (Law.array (Noise.laws P m 0 σ)).mean
  funext y
  apply congrArg (fun u : Law (A × Tag.Bits) => u.mass a)
  refine update_agree ψ f R e freq g z t _ _ _ fun i hi => ?_
  have hi' : i ≠ j := by rintro rfl; exact hj hi
  exact Function.update_of_ne hi' b y

theorem inactive_zero (ψ : RealTest) (f : I → RealTest) (R : Tag.Vector I → Law A)
    (e : Tag.Gain) (freq : ℝ) (g : J → RealTest) {m l : ℕ} (z t : ℝ)
    {j : ↥(box m)} (hj : j ∉ active ψ f g m) (P : Sensor (A × Tag.Bits) 0 l)
    (v : A × Tag.Bits → ℝ) (hv : ∑ b, v b = 0) (a : A × Tag.Bits) (σ : Ω) :
    ∑ b, v b * factor (Mask.update ψ f R e freq g m z t) P j b a σ = 0 := by
  simp_rw [factor_constant ψ f R e freq g z t hj P _ a σ]
  rw [← Finset.sum_mul, hv, zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection
end
