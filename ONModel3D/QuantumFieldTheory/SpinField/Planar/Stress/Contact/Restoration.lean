module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Restore

/-! Iterate the parity-preserving truncation until the comparison cube has
macroscopic physical radius. The prediction is used at every step.
The only spatially averaged observable is the bounded truncation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

open Critical.Interaction (Kernel)
open QFTInfra.Field.CorrelationFunction
open NonGaussian

namespace ContactGrid

variable {n : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {J : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ} {a : ℕ → Spacing}
    {D : Calibration} {W : Part → Width} {b : Spacing}

open WallGate (Cost)

variable {X H : Observable} {d R P U σ : ℝ}

theorem preserves_sub (h : PreservesParity X H) : PreservesParity X (X - H) := by
  intro π s δ hd he τ
  rw [Pi.sub_apply, Pi.sub_apply, he, h π s δ hd he, mul_sub]

def Restored (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (n : ℕ) (b : Spacing) (R σ U P F : ℝ) (t₀ : ℕ) : Prop :=
  ∀ (Z : Finset Site) (q : Site → ℝ) (Y : Fin n → Finset Site) (g : Fin n → Site → ℝ)
    (l : Fin n → Fin 2), CenterBound b Z q P → PacketData b R U Z Y g →
    ∀ t : ℕ, t₀ ≤ t → ∀ X : Observable,
      IsBoundedObservable X → DependsOn X (box t : Set Site) → StressParity X →
      |cutPairing ν X z b l Z q Y g t| ≤ F * prediction X t * (b.val * t) ^ σ

theorem packet_restore (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M J K Δ)
    (hc : ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop,
      Cost betaChi (box (4*r)) (box r) (cubeWall (4*r)) C)
    (he : ∃ H : ℝ, 0 < H ∧ ∀ᶠ r : ℕ in atTop, ∀ m : ℕ, 8*r ≤ m →
      Cost betaChi (box m \ box (4*r)) (box m \ box (8*r)) (cubeWall (4*r+1)) H)
    (htr : Truncation σ) (hσ : 0 < σ) (hs : σ < 1)
    (n : ℕ) (hd : Δ < d) (hd' : d < 1) :
    ∃ t₀ : ℕ, 0 < t₀ ∧ ∀ R : ℝ, 8 ≤ R → ∀ U P : ℝ, 0 < U → 0 < P →
      ∃ F : ℝ, 0 < F ∧ ∀ᶠ b : Spacing in atBot, Restored ν z n b R σ U P F t₀ := by
  obtain ⟨r₀, hr₀⟩ := comparison_uniform hν hS h hc he n hd hd'
  obtain ⟨m, hm, B, hB, ht⟩ := htr
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1
    (((eventually_gt_atTop 0).and (eventually_ge_atTop r₀)).and ht)
  have ht₀' := (ht₀ t₀ le_rfl).1.1
  have hm' : 2 ≤ m := by omega
  obtain ⟨V, hV, hv⟩ := spatial_bound hν
  refine ⟨t₀, ht₀', ?_⟩
  intro R hR U P hU hP
  have hR' : 0 < R := by linarith only [hR]
  obtain ⟨C, hC, hc⟩ := hr₀ R hR'
  obtain ⟨L, hL, hl⟩ := packet_square hν hS h n hd hd' hR'
  let A := max (P * C * U ^ n) (restoreCost n P U C L V B)
  have hA : 0 < A := lt_max_of_lt_left (by positivity)
  obtain ⟨F, hF, hb⟩ := restore_bound hm' hσ hs hA
  refine ⟨F, hF, ?_⟩
  filter_upwards [hc, hl, eventually_le_atBot (⟨1, one_pos⟩ : Spacing)] with b hcmp hsq hmesh
  intro Z q Y g l hq hg
  let Good (t : ℕ) (X : Observable) := t₀ ≤ t ∧ IsBoundedObservable X ∧
    DependsOn X (box t : Set Site) ∧ StressParity X
  let E (t : ℕ) (X : Observable) := |cutPairing ν X z b l Z q Y g t|
  have hstop (t : ℕ) (X : Observable) (hx : Good t X) :
      E t X ≤ A * prediction X t := by
    obtain ⟨ht, hX, hs', _⟩ := hx
    have hz := hcmp.finish_sum hC.le hX hs' (ht₀ t ht).1.2 hmesh hq hg l
    exact hz.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (prediction_nonneg _ _))
  have hstep (t : ℕ) (X : Observable) (hx : Good t X)
      (hr : b.val * ((m*t : ℕ) : ℝ) < 1) :
      ∃ Y, Good (m*t) Y ∧ prediction Y (m*t) ≤ (m : ℝ)^(-σ) * prediction X t ∧
        E t X ≤ A * prediction X t * (b.val * ((m*t : ℕ) : ℝ)) + E (m*t) Y := by
    obtain ⟨ht, hX, hs', ho⟩ := hx
    have hmt : t ≤ m*t := Nat.le_mul_of_pos_left t (by omega)
    have hp : 0 < m*t := ht₀'.trans_le (ht.trans hmt)
    obtain ⟨H, hH, hsH, hu, hpred, hpar⟩ := (ht₀ t ht).2 X hX hs'
    have he := restore_step hcmp hC hsq hL hv hV hB hX hs' hH hsH hu (ho.preserve hpar)
      (ht₀ t ht).1.2 hmt hp hr.le hR hd' hq hg l
    refine ⟨X-H, ⟨ht.trans hmt, hX.sub hH, ?_, ho.preserve (preserves_sub hpar)⟩, hpred, ?_⟩
    · intro τ η hτ
      exact congrArg₂ (· - ·) (dependsOn_box_mono hmt hs' hτ) (hsH hτ)
    · exact he.trans (add_le_add_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (prediction_nonneg _ _))
        (mul_nonneg b.property.le (Nat.cast_nonneg _))) _)
  intro t ht X hX hs' ho
  exact hb b Good (fun r A => prediction A r) E (fun _ _ hx => ht₀'.trans_le hx.1)
    (fun _ _ _ => prediction_nonneg _ _) (fun r A hx _ => hstop r A hx) hstep t X
    ⟨ht, hX, hs', ho⟩

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
