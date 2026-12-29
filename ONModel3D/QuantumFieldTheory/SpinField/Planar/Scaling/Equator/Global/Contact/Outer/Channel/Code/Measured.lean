module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Code.Amplitude
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Code.Read
import Mathlib.Tactic.Positivity

/-! The measured reconstructed density gives the finite conditional
quantum blocks, with a trace-test error on both channel actions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel

open Matrix
open scoped Kronecker

variable {X Y I J U V Z : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  [Fintype U] [Fintype V] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq I]
  [DecidableEq J] [DecidableEq U] [DecidableEq V]

def labelGram (S : Matrix ((I × U) × (J × V)) Z ℝ) (uv : U × V) :
    Matrix (I × J) (I × J) ℝ :=
  labelAmplitude S uv.1 uv.2 * (labelAmplitude S uv.1 uv.2)ᵀ

omit [DecidableEq I] [DecidableEq J] in
private theorem reconstructed_read (ix : X × U → I) (iy : Y × V → J)
    (L : U → Matrix X I ℝ) (R : V → Matrix Y J ℝ)
    (S : Matrix ((I × U) × (J × V)) Z ℝ)
    (hL : ∀ u x i, 0 ≤ L u x i) (hR : ∀ v y j, 0 ≤ R v y j)
    (hl : ∀ u x i, ix (x,u) ≠ i → L u x i = 0)
    (hr : ∀ v y j, iy (y,v) ≠ j → R v y j = 0) :
    let F := (reconstructedDensity ix iy L R S).map Real.sqrt
    ((readRecord X U).tensor (readRecord Y V)).map (F * Fᵀ) =
      registeredBlocks (fun u => (L u).map Real.sqrt) (fun v => (R v).map Real.sqrt)
        (labelGram S) := by
  intro F
  rw [read_pair, registeredBlocks_eq_block]
  congr 1
  funext uv
  have he := reconstructed_slice ix iy L R S hL hR hl hr uv.1 uv.2
  let s : X × Y → (X × U) × (Y × V) := fun xy => ((xy.1,uv.1),(xy.2,uv.2))
  change (F * Fᵀ).submatrix s s = _
  have hs : (F * Fᵀ).submatrix s s = (F.submatrix s id) * (F.submatrix s id)ᵀ := by
    ext a b
    rfl
  rw [hs, he]
  simp only [labelGram, transpose_mul, Matrix.mul_assoc]

omit [DecidableEq X] [DecidableEq Y] in
private theorem label_projection (ix : X × U → I) (iy : Y × V → J)
    (L : U → Matrix X I ℝ) (R : V → Matrix Y J ℝ)
    (S : Matrix ((I × U) × (J × V)) Z ℝ)
    (hL : ∀ u x i, 0 ≤ L u x i) (hR : ∀ v y j, 0 ≤ R v y j)
    (hl : ∀ u x i, ix (x,u) ≠ i → L u x i = 0)
    (hr : ∀ v y j, iy (y,v) ≠ j → R v y j = 0)
    (ha : ∀ u v i j z, S ((i,u),(j,v)) z ≠ 0 →
      (∑ x, L u x i) = 1 ∧ (∑ y, R v y j) = 1) :
    registeredBlocks (fun u => ((L u).map Real.sqrt)ᵀ * (L u).map Real.sqrt)
      (fun v => ((R v).map Real.sqrt)ᵀ * (R v).map Real.sqrt) (labelGram S) =
      Redraw.block (labelGram S) := by
  rw [registeredBlocks_eq_block]
  congr 1
  funext uv
  rw [conditional_gram (L uv.1) (fun x => ix (x,uv.1)) (hL _) (hl _),
    conditional_gram (R uv.2) (fun y => iy (y,uv.2)) (hR _) (hr _),
    diagonal_kronecker_diagonal]
  let D : Matrix (I × J) (I × J) ℝ :=
    diagonal fun ij => (∑ x, L uv.1 x ij.1) * (∑ y, R uv.2 y ij.2)
  have he : D * labelAmplitude S uv.1 uv.2 = labelAmplitude S uv.1 uv.2 := by
    ext ⟨i,j⟩ z
    rw [show D = diagonal _ from rfl, diagonal_mul]
    change ((∑ x, L uv.1 x i) * (∑ y, R uv.2 y j)) *
      Real.sqrt (S ((i,uv.1),(j,uv.2)) z) = _
    by_cases hz : S ((i,uv.1),(j,uv.2)) z = 0
    · simp [labelAmplitude, hz]
    · obtain ⟨h₁,h₂⟩ := ha uv.1 uv.2 i j z hz
      simp [labelAmplitude, h₁, h₂]
  change D * (labelAmplitude S uv.1 uv.2 * (labelAmplitude S uv.1 uv.2)ᵀ) * Dᵀ = _
  rw [← Matrix.mul_assoc, Matrix.mul_assoc (D * _), ← transpose_mul, he]
  rfl

private theorem close_symm {A : Type} [Fintype A] [DecidableEq A] {ε : ℝ}
    {ρ σ : Matrix A A ℝ} (h : Close ε ρ σ) : Close ε σ ρ := by
  intro X
  have hh := h X
  simp only [Matrix.sub_mul, trace_sub] at hh ⊢
  rw [abs_sub_comm]
  exact hh

theorem code_density [Nonempty X] [Nonempty Y] [Nonempty I] [Nonempty J]
    [Nonempty U] [Nonempty V]
    (ix : X × U → I) (iy : Y × V → J) (L : U → Matrix X I ℝ) (R : V → Matrix Y J ℝ)
    (S : Matrix ((I × U) × (J × V)) Z ℝ)
    {P : Matrix ((X × U) × (Y × V)) Z ℝ} {δ : ℝ}
    (hL : ∀ u x i, 0 ≤ L u x i) (hR : ∀ v y j, 0 ≤ R v y j)
    (hl : ∀ u x i, ix (x,u) ≠ i → L u x i = 0)
    (hr : ∀ v y j, iy (y,v) ≠ j → R v y j = 0)
    (hcl : ∀ u i, (∑ x, L u x i) = 0 ∨ (∑ x, L u x i) = 1)
    (hcr : ∀ v j, (∑ y, R v y j) = 0 ∨ (∑ y, R v y j) = 1)
    (ha : ∀ u v i j z, S ((i,u),(j,v)) z ≠ 0 →
      (∑ x, L u x i) = 1 ∧ (∑ y, R v y j) = 1)
    (hS : ∀ ij z, 0 ≤ S ij z) (hP : ∀ xy z, 0 ≤ P xy z)
    (hp : ∑ z, ∑ xy, P xy z = 1) (hq : ∑ z, ∑ xy, reconstructedDensity ix iy L R S xy z = 1)
    (hδ : (∑ z, ∑ xy, |P xy z - reconstructedDensity ix iy L R S xy z|) ≤ δ) :
    let ρ := P.map Real.sqrt * (P.map Real.sqrt)ᵀ
    let τ := Redraw.block (labelGram S)
    ∃ (ea : Channel (X × U) (I × U)) (eb : Channel (Y × V) (J × V))
      (da : Channel (I × U) (X × U)) (db : Channel (J × V) (Y × V)),
      Close (2 * Real.sqrt δ) τ ((ea.tensor eb).map ρ) ∧
      Close (2 * Real.sqrt δ) (((readRecord X U).tensor (readRecord Y V)).map ρ)
        ((da.tensor db).map τ) := by
  intro ρ τ
  let Q := reconstructedDensity ix iy L R S
  have hQ (xy : (X × U) × (Y × V)) (z : Z) : 0 ≤ Q xy z :=
    mul_nonneg (mul_nonneg (hL _ _ _) (hR _ _ _)) (hS _ _)
  have h0 := (Close.sqrt_density hP hQ hp hq hδ).map (by positivity)
    ((readRecord X U).tensor (readRecord Y V))
  rw [reconstructed_read ix iy L R S hL hR hl hr] at h0
  obtain ⟨ea,eb,da,db,hc⟩ := pair_code (fun u => (L u).map Real.sqrt) (fun v => (R v).map Real.sqrt)
    (fun u => conditional_amplitude (L u) (fun x => ix (x,u)) (hL _) (hl _) (hcl u))
    (fun v => conditional_amplitude (R v) (fun y => iy (y,v)) (hR _) (hr _) (hcr v))
  have hc' := hc (labelGram S)
  dsimp only at hc'
  rw [label_projection ix iy L R S hL hR hl hr ha] at hc'
  refine ⟨ea.comp (readRecord X U),eb.comp (readRecord Y V),da,db,?_,?_⟩
  · simp only [τ]
    rw [map_tensor_comp, ← hc'.1]
    exact close_symm (h0.map (by positivity) (ea.tensor eb))
  · simp only [τ]
    rw [hc'.2]
    exact h0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel
end
