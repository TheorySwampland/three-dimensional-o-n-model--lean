module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Minor
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Family

/-! The seventh norm after deleting slots, with the factorial at the full order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open MeasureTheory Finset Matrix Ladder Endpoint Report


open Schatten (norm Below)
open Ladder.Insert (Pick)
open Ladder.Walk (Entry)
open scoped Classical

variable {K J R L d u r m : ℕ} {s w A v : ℝ} {p : ℤ}

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {V : Finset Site} {P : Protocol ↥V K} {ι : Type}
    {𝒯 : Test i j ν R L J A P ι} {g : ℕ → Record K → SpinConfiguration N → ℝ}
    {k : ℕ} {ξ : Record K}

theorem minor_norm (h : Keeping P (signal i j _) 𝒯.pass g)
    (hq : Regular (signal i j V) ν.toMeasure) (hQ : ∀ x, Walk.Tame ν.toMeasure (scaled i j ν R V x))
    (b : ι) (hk : k ≤ K) (hπ : 1/2 ≤ P.cond (signal i j _) ν.toMeasure k (g K) ξ)
    (D : Set ↥V) (S : Pick d u) (e : Fin (d+u)) (p : ℤ) (hv : 0 < v) :
    let Q := scaled i j ν R V
    let E := center P (signal i j V) ν.toMeasure (g K) k ξ
    let Z := Cap.table A L R p Q E (Cap.slots A R p e D) S.valᶜ
    let c := fun y : Fin u → ↥V => subweight A L R v p e D S.valᶜ (retain S y)
    √(norm (7/2) (groupMatrix c (fun y => (⟨u,y⟩ : Entry ↥V)) ((h.walk hq).pairTable Q k ξ))) ≤
      2 * Cap.normalize (d+u) v * √(norm (7/2) (gram (fun F => P.cond (signal i j V) ν.toMeasure k
        (fun η σ => 𝒯.pass b η σ * F σ) ξ) Z)) := by
  intro Q E Z c
  let c₀ := fun y : Fin u → ↥V => Cap.height A L R (d+u) p (retain S y) *
    Cap.mask (Cap.slots A R p e D) S.valᶜ (retain S y)
  let B := fun c => groupMatrix c (fun y : Fin u → ↥V => (⟨u,y⟩ : Entry ↥V))
    ((h.walk hq).pairTable Q k ξ)
  let M := gram (fun F => P.cond (signal i j V) ν.toMeasure k
    (fun η σ => 𝒯.pass b η σ * F σ) ξ) Z
  have h₁ : (B c₀).PosSemidef := groupMatrix_pos _ _ ((h.walk hq).kernel_pair hQ k ξ)
  have h₂ : Below (B c₀) ((4:ℝ) • M.submatrix (retain S) (retain S)) :=
    minor_below h hq hQ b hk hπ D S e p
  have h₃ := Schatten.norm_mono (by norm_num : (1:ℝ) ≤ 7/2) h₁ h₂
  rw [Schatten.norm_smul (by norm_num),abs_of_pos (by norm_num)] at h₃
  have h₄ := Schatten.norm_part_le (by norm_num : (1:ℝ) < 7/2) M
    (retain_inj S) (retain_inj S)
  have h₅ : B c = (Cap.normalize (d+u) v)^2 • B c₀ := by
    ext x y
    simp only [B,c,c₀,subweight,groupMatrix,of_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  have hn : 0 ≤ Cap.normalize (d+u) v := by unfold Cap.normalize; positivity
  change √(norm (7/2) (B c)) ≤ _
  rw [h₅,Schatten.norm_smul (by norm_num),abs_of_nonneg (sq_nonneg _),
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hn]
  have h₆ := Real.sqrt_le_sqrt (h₃.trans (mul_le_mul_of_nonneg_left h₄ (by norm_num)))
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show √(4:ℝ) = 2 by norm_num] at h₆
  exact (mul_le_mul_of_nonneg_left h₆ hn).trans_eq (by change _ = _ * √(norm (7/2) M); ring)

/-- The original static test applies at the center of the actual kept event. -/
theorem fixed_norm (hN : 2 ≤ N.val) (hij : i ≠ j)
    (hR : 0 < R) (hs : ∀ x : ↥V, 0 < x.val 0 ∧ x.val 0 ≤ (R:ℤ))
    (h : Keeping P (signal i j _) 𝒯.pass g) (b : ι)
    (hπ : 1/2 ≤ P.cond (signal i j _) ν.toMeasure k (g K) ξ)
    (hl : LowSmall (center P (signal i j V) ν.toMeasure (g K) k ξ) (scaled i j ν R V)
      (𝒯.mirror b) R (𝒯.order b) A) (hh : Cap.High 𝒯 b k ξ)
    (e : Fin (𝒯.order b)) (t : ℤ) (z : ℝ) (hz : 1/R ≤ z) (hz' : z ≤ 1)
    (B : Finset (Fin (𝒯.order b))) :
    let Q := scaled i j ν R V
    let E := center P (signal i j V) ν.toMeasure (g K) k ξ
    let Z := Cap.table A L R (𝒯.mirror b) Q E (Cap.slots A R (𝒯.mirror b) e (band V t z R)) B
    √(norm (7/2) (gram (fun F => P.cond (signal i j V) ν.toMeasure k
      (fun η σ => 𝒯.pass b η σ * F σ) ξ) Z)) ≤
      Cap.Trial.baseSize (𝒯.order b) * Cap.factor e (z^(1/50:ℝ)) B := by
  intro Q E Z
  rw [Real.sqrt_eq_rpow]
  exact Cap.trial_high hN hij hR hs h b k ξ hh k le_rfl (Nat.le_succ _)
    ξ (Same.refl _ _) ⟨hπ,hl⟩ e t z hz hz' B

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
