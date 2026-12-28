module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Noise.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Letter.Table

/-! The conditional mean vector is the translated weighted spin
reading. Conditional output errors are estimated on the same
spin configuration for both fine sensors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Noise

open MeasureTheory StatisticalMechanics Layer.Match
open Layer.Band.Tree (combine one child)
open Stress.Fixed.Construction.Mesh.Root
open UniqueCFT.Report (Law)
local notation "Ω" => SpinConfiguration 2

variable {A B J : Type} [Fintype A] [Fintype B] [Fintype J]
    {o : Site} {l m : ℕ} {P Q : Sensor A o l}
    {H : Fin 2 → A → ℝ} {F G : Fin 2 → Ω → ℝ}
    {w : J → Site → ℝ} {j : J → Fin 2} {z b L : ℝ} {T : (J → ℝ) → Law B}

def average (o : Site) (l m : ℕ) (F : Fin 2 → Ω → ℝ) (z : ℝ)
    (w : J → Site → ℝ) (j : J → Fin 2) (i : Site) (σ : Ω) (d : J) :=
  coarse (Block.center o (combine m l) i) l m z F (w d) (j d) σ

omit [Fintype J] in
theorem average_continuous (hF : ∀ j, Continuous (F j)) (o : Site) (l m : ℕ) (z : ℝ)
    (w : J → Site → ℝ) (j : J → Fin 2) (i : Site) :
    Continuous (average o l m F z w j i) :=
  continuous_pi fun _ => continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (continuous_const.mul ((hF _).comp (continuous_shift _)))

def scaled (m : ℕ) (w : J → Site → ℝ) (z : ℝ) (d : J) (u : ↥(box m)) := w d u.val * z

def laws (P : Sensor A o l) (m : ℕ) (i : Site) (σ : Ω) (u : ↥(box m)) :=
  P.read σ (child m i u)

theorem expected_eq (hp : Draw.Marker P H F) (m : ℕ) (z : ℝ) (w : J → Site → ℝ)
    (j : J → Fin 2) (i : Site) (σ : Ω) :
    expected (laws P m i σ) (column (scaled m w z) (H ∘ j)) = average o l m F z w j i σ := by
  funext d
  rw [expected_column]
  exact hp.average m σ z i (w d) (j d)

theorem output_eq (P : Sensor A o l) (m : ℕ) (H : Fin 2 → A → ℝ)
    (z : ℝ) (w : J → Site → ℝ) (j : J → Fin 2) (T : (J → ℝ) → Law B)
    (i : Site) (σ : Ω) :
    output (laws P m i σ) (scaled m w z) (H ∘ j) T =
      (one P m (Draw.step m H z w j T)).output.read σ i := by
  have he (y : Word A m) :
      input (column (scaled m w z) (H ∘ j)) y = Draw.signals m H z w j y :=
    funext fun d => input_column _ _ y d
  simp only [output,he]
  rfl

theorem actual (ht : ∀ a, Control (fun x => (T x).mass a) L)
    (hb : 0 ≤ b) (hw : ∀ d, ∀ x ∈ box m, |w d x * z| ≤ b)
    (hp : Draw.Marker P H F) (hq : Draw.Marker Q H G) (j : J → Fin 2)
    (i : Site) (σ : Ω) :
    let U := average o l m F z w j i σ
    let V := average o l m G z w j i σ
    let K := Draw.step m H z w j T
    ((one P m K).output.distance (one Q m K).output i σ)^2 ≤
      2 * Draw.variation (T U) (T V)^2 +
      linear B J L (charge ↥(box m) b) * ‖U-V‖^2 +
      single B ↥(box m) L b * ∑ u : ↥(box m), (P.distance Q (child m i u) σ)^2 := by
  have hh (d : J) (u : ↥(box m)) : |scaled m w z d u| ≤ b := hw d _ u.property
  have hs := square (laws P m i σ) (laws Q m i σ) (scaled m w z) (H ∘ j)
    ht hb hh (fun d => hp.bounded (j d))
  dsimp only at hs
  rw [output_eq,output_eq,expected_eq hp,expected_eq hq] at hs
  exact hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Noise
end
