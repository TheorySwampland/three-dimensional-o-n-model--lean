module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Gap
public import UniqueCFT.Entropy.Partition.Sample
public import UniqueCFT.Entropy.Contact.Region
public import UniqueCFT.Geometry.Pulse.LineBox
import Mathlib.Tactic.Linarith

/-! Center the pair used by the strip estimate inside the two
target rectangles before choosing an original lattice placement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle

open Set MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open UniqueCFT.Geometry.Pulse (lineBox isOpen_lineBox isBounded_lineBox)

def innerDepth (D θ : ℝ) := D/2 + 2*θ

def innerLength (D θ : ℝ) := D^2 - D/2 + 2*θ

def inset (D θ : ℝ) := D/4 - θ

def innerUpper (D θ : ℝ) : Set ℂ :=
  lineBox (inset D θ) (-innerDepth D θ - θ) (innerLength D θ) (innerDepth D θ)

def innerLower (D θ : ℝ) : Set ℂ :=
  lineBox (inset D θ) (2 + θ) (innerLength D θ) (innerDepth D θ)

private theorem closure_box {x y w d : ℝ} {z : ℂ} (hz : z ∈ closure (lineBox x y w d)) :
    x ≤ z.re ∧ z.re ≤ x + w ∧ y ≤ z.im ∧ z.im ≤ y + d := by
  have hc : IsClosed {u : ℂ | x ≤ u.re ∧ u.re ≤ x + w ∧ y ≤ u.im ∧ u.im ≤ y + d} :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
        ((isClosed_le continuous_const Complex.continuous_im).inter
          (isClosed_le Complex.continuous_im continuous_const)))
  refine closure_minimal (t := {u : ℂ | x ≤ u.re ∧ u.re ≤ x + w ∧ y ≤ u.im ∧ u.im ≤ y + d})
    ?_ hc hz
  rintro u ⟨h₁,h₂,h₃,h₄⟩
  exact ⟨h₁.le,h₂.le,h₃.le,h₄.le⟩

theorem upper_inside {D θ : ℝ} (hD : 16 ≤ D) (hθ : θ ∈ Ioc (0:ℝ) (1/8)) :
    closure (innerUpper D θ) ⊆ lineBox 0 (-D) (D^2) D := by
  intro z hz
  obtain ⟨ha,hb,hc,hd⟩ := closure_box hz
  simp only [inset, innerLength, innerDepth] at ha hb hc hd
  exact ⟨by linarith only [ha,hD,hθ.2], by linarith only [hb,hD,hθ.2],
    by linarith only [hc,hD,hθ.2], by linarith only [hd,hθ.1]⟩

theorem lower_inside {D θ : ℝ} (hD : 16 ≤ D) (hθ : θ ∈ Ioc (0:ℝ) (1/8)) :
    closure (innerLower D θ) ⊆ lineBox 0 2 (D^2) D := by
  intro z hz
  obtain ⟨ha,hb,hc,hd⟩ := closure_box hz
  simp only [inset, innerLength, innerDepth] at ha hb hd
  exact ⟨by linarith only [ha,hD,hθ.2], by linarith only [hb,hD,hθ.2],
    by linarith only [hc,hθ.1], by linarith only [hd,hD,hθ.2]⟩

private theorem box_window (x y w d : ℝ) : Window (lineBox x y w d) :=
  ⟨(isOpen_lineBox x y w d).measurableSet, isBounded_lineBox x y w d⟩

theorem upper_window (D θ : ℝ) : Window (innerUpper D θ) := box_window _ _ _ _

theorem lower_window (D θ : ℝ) : Window (innerLower D θ) := box_window _ _ _ _

private theorem scale_box {N : ℝ} (hn : 0 < N) (x y w d : ℝ) :
    magnify N (lineBox x y w d) = lineBox (N*x) (N*y) (N*w) (N*d) := by
  have he (z : ℂ) :
      N • z ∈ lineBox (N*x) (N*y) (N*w) (N*d) ↔ z ∈ lineBox x y w d := by
    simp only [lineBox, mem_ofPred_eq, Complex.smul_re, Complex.smul_im, smul_eq_mul,
      ← mul_add, mul_lt_mul_iff_right₀ hn]
  ext z
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact (he u).mpr hu
  intro hz
  have h := smul_inv_smul₀ hn.ne' z
  exact ⟨N⁻¹ • z,(he _).mp (h.symm ▸ hz),h⟩

theorem average_inner (S : Finset Site → ℝ) (hs : TranslationInvariant S) (he : S ∅ = 0)
    {N : ℝ} (hn : 0 < N) (D θ : ℝ) :
    Integrable (sampleInfo S (magnify N (innerUpper D θ)) (magnify N (innerLower D θ))) law ∧
      (∫ ω, sampleInfo S (magnify N (innerUpper D θ)) (magnify N (innerLower D θ)) ω ∂law) =
        inner S N D θ := by
  let A := magnify N (innerUpper D θ)
  let B := magnify N (innerLower D θ)
  let d := innerDepth D θ * N
  let w := (2+2*θ)*N
  let ℓ := innerLength D θ * N
  let a : ℂ := ⟨-N * inset D θ, N * θ⟩
  have hA (z : ℂ) : z ∈ A ↔ a + z ∈ band (-d) 0 ℓ := by
    change z ∈ magnify N (innerUpper D θ) ↔ _
    rw [innerUpper, scale_box hn]
    simp only [lineBox, mem_ofPred_eq, mem_band,
      Complex.add_re, Complex.add_im, a, d, ℓ]
    constructor <;> rintro ⟨h₁,h₂,h₃,h₄⟩ <;>
      exact ⟨by linarith only [h₃], by linarith only [h₄], by linarith only [h₁], by linarith only [h₂]⟩
  have hB (z : ℂ) : z ∈ B ↔ a + z ∈ band w (w+d) ℓ := by
    change z ∈ magnify N (innerLower D θ) ↔ _
    rw [innerLower, scale_box hn]
    simp only [lineBox, mem_ofPred_eq, mem_band,
      Complex.add_re, Complex.add_im, a, d, w, ℓ]
    constructor <;> rintro ⟨h₁,h₂,h₃,h₄⟩ <;>
      exact ⟨by linarith only [h₃], by linarith only [h₄], by linarith only [h₁], by linarith only [h₂]⟩
  have ha := window_band (-d) 0 ℓ
  have hb := window_band w (w+d) ℓ
  have ha' := (upper_window D θ).magnify hn
  have hb' := (lower_window D θ).magnify hn
  obtain ⟨hi,hm⟩ := sampleInfo_average he ha' hb'
  refine ⟨hi,?_⟩
  rw [hm, average_translate hs ha ha' a hA, average_translate hs hb hb' a hB,
    average_translate hs (ha.union hb) (ha'.union hb') a (fun z => by
      change z ∈ A ∨ z ∈ B ↔ a + z ∈ band (-d) 0 ℓ ∨ a + z ∈ band w (w+d) ℓ
      rw [hA, hB])]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle
end
