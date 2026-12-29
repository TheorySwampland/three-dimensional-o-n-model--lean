module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Corner.Recovery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Corner.Horizontal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Isometry.Corner.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Corner.Both
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Isometry.Digit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Assembly.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Axis.Offset

/-! Apply the common strip recovery to normalized operators with fixed spatial support. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Corner

open MeasureTheory UniqueCFT.Entropy
open NonGaussian (betaChi)
open Light.Plane (Whole step)
open Light.Frequency (displacedSample)
open Recovery.Plane.Sheet.Mirror (OnSide)
open Recovery.Plane.Sheet.Mirror.Assembly (tested_fixed)
open Symmetry (Flip)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

private theorem flip_smul (hν : IsFreeBoundaryState betaChi ν) (z : ℂ) (P : Whole ν →L[ℂ] Whole ν) :
    flip hν (z • P) = z • flip hν P := by
  ext x : 1
  simp only [flip_apply, smul_apply, map_smul]

private theorem carried_zero (hν : IsFreeBoundaryState betaChi ν) (P : Whole ν →L[ℂ] Whole ν) :
    carried hν P 0 0 = P := by
  simp [carried, along]

theorem normalized (hν : IsFreeBoundaryState betaChi ν) {a b d p η t γ C : ℝ} {N : ℕ}
    {m n u v : ℤ} (h : Full hν p η) (hη : 0 < η) (hN : 0 < N)
    (hm : m ≤ n) (hn : 2*a*(N : ℝ) ≤ ((n-m).toNat : ℝ))
    (hu : u ≤ v) (hv : 2*b*(N : ℝ) ≤ ((v-u).toNat : ℝ))
    (hrec : RecoveryOn a b d p η t γ C N) {x y : Whole ν} (hx : Both hν m u x)
    (hy : Both hν m u y) {B D : Finset Sweep.Site} {K J : ℝ} {P Q : Whole ν →L[ℂ] Whole ν}
    (hp : Light.Edge.Fixed hν B K P) (hq : Light.Edge.Fixed hν D J Q) (hK : 0 < K) (hJ : 0 < J)
    (hB : OnSide 0 true n B) (hD : OnSide 0 false m D)
    (hB' : OnSide 0 true v (B.map Flip.swap.site.toEmbedding))
    (hD' : OnSide 0 false u (D.map Flip.swap.site.toEmbedding)) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ s : ℂ, |s.re| ≤ t → |s.im| ≤ d → ‖f s‖ ≤ 1) ∧
      ∀ l : ℤ, l ≠ 0 → l.natAbs ≤ ⌊t*(N : ℝ)⌋₊ →
        ‖f ((l : ℂ)/N) -
          displacedSample (step hν) ((K : ℂ)⁻¹ • P) ((J : ℂ)⁻¹ • Q) x y N l‖ ≤
          C*Real.exp (-γ*(N : ℝ)) := by
  let P₀ := (K : ℂ)⁻¹ • P
  let Q₀ := (J : ℂ)⁻¹ • Q
  let S : Table := fun i j l => displacedSample (step hν) (carried hν P₀ i j) Q₀ x y N l
  have haxis : (0 : Fin 2).succ ≠ 0 := Fin.succ_ne_zero _
  have hread : Reads a b p η N S :=
    horizontal hν h hη hN hm hn b hx.1 hy.1
      (tested_fixed hν hp hK true haxis n hB) (tested_fixed hν hq hJ false haxis m hD)
  have hp' : Light.Edge.Fixed hν (B.map Flip.swap.site.toEmbedding) K (flip hν P) :=
    Flip.swap.fixed_digit hν hp
  have hq' : Light.Edge.Fixed hν (D.map Flip.swap.site.toEmbedding) J (flip hν Q) :=
    Flip.swap.fixed_digit hν hq
  obtain ⟨G, hG, he⟩ := horizontal hν h hη hN hu hv a hx.2 hy.2
    (tested_fixed hν hp' hK true haxis v hB') (tested_fixed hν hq' hJ false haxis u hD')
  have hread' : Reads b a p η N (Function.swap S) := by
    refine ⟨G, hG, fun i j l hl hlN => ?_⟩
    have he' := he i j l hl hlN
    rw [← flip_smul hν _ P, ← flip_smul hν _ Q, sample_flip hν _ _ x y N j i l] at he'
    exact he'
  obtain ⟨f, hf, hb, herr⟩ := hrec S hread hread'
  refine ⟨f, hf, hb, fun l hl hlN => ?_⟩
  simpa only [S, carried_zero] using herr l hl hlN

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Corner
end
