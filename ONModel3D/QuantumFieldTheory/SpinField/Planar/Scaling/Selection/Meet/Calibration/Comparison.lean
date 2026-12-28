module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse.Shield
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Fixed

/-! Read from the one-sided actual expansion and the true stationary
history. The comparison uses the local reports from the speed window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration

open Real Filter Finset

open Marker WordJet PowerSeries

variable {ι E : Type*} {l : Filter ι} {a : ι → ℝ} {t : ι → Table}
    {D : ℕ} {C B K c : ℝ}

/-- At each chosen depth the same actual expansion is tested on every
local step. The stationary side contributes real probabilities only. -/
def Comparison (l : Filter ι) (a : ι → ℝ) (t : ι → Table) (D : ℕ) (B : ℝ) : Prop :=
  (∀ᶠ s in l, Subword (t s).atoms (t s).q (t s).legs
    (fun x i => |coeff 0 ((t s).leg x i).f|) (2*B)) ∧
  (∀ i p, ∀ᶠ s in l, (t s).Individual (√(a s))⁻¹ i p (√(a s))⁻¹) ∧
  ∃ (H : ι → Sparse.History) (v : ∀ s, Fixed.Axis (H s)) (N : ℕ)
    (J I : Type) (d : ℕ → J → ι → ℝ) (r : ℕ → I → ι → ℝ) (b : ℝ) (F : ι → ℝ),
    Fixed.Source l a H v N ∧ Fixed.Tests l a H v d r ∧
    (∀ A : ℕ, ∀ᶠ s in l, (H s).Accurate (a s ^ (1-1/4:ℝ))
      (a s ^ A) (a s ^ A) (√(a s))) ∧
    0 ≤ b ∧ (∀ᶠ s in l, 0 ≤ F s ∧ 1 + F s ≤ exp (b * depth a D s)) ∧
    ∀ m, ∀ᶠ s in l, (t s).Observed (H s).law
      (fun x => Fixed.evaluate (a s) m ((v s).full x (H s).length)) m (F s)

theorem Comparison.word {z : ι → ℝ}
    (h : Comparison l a t D B) (ha : PositiveScale l a) (hb : 1 ≤ B) (hk : 0 ≤ K)
    (hl : ∀ᶠ s in l, ((t s).legs.card : ℝ) ≤ C * window a s)
    (hr : ∀ᶠ s in l, Restored (t s) (z s) (depth a D s) B K c) :
    Word l a D t z C B K c := by
  obtain ⟨hs,hi,H,v,N,J,I,d,r,b,F,hu,ht,hc,hb',hf,ho⟩ := h
  exact hu.word ha ht hc hb hk hl hr hs hi hb' hf ho

variable {J I : Type} [NormedAddCommGroup E] {y : ι → ℤ → E} {w : ι → ℝ}
    {u : ι → ℤ → ℝ} {P : ι → Set Report} {H : ι → Sparse.History} {v : ∀ s, Fixed.Axis (H s)}
    {d : ℕ → J → ι → ℝ} {r : ℕ → I → ι → ℝ} {L b : ℝ} {F : ι → ℝ} {M N R : ℕ}

theorem of_reports (hp : LocalReports l w M y u L R P) (hL : 0 < L) (hM : 0 < M)
    (hs : Small l (fun s => y s 0) w) (hw : ∀ᶠ s in l, 0 < w s)
    (hu : Envelope l (fun s => L * window a s) w (fun s j => |u s j|))
    (ha : a = scale (fun s => y s 0) w M) (hc : 0 < c)
    (he : ∀ᶠ s in l, (H s).Shield (exp (C * window a s - c * window a s ^ 3)))
    (ht : ∀ᶠ s in l, ∀ i < (H s).length,
      ((H s).step i).joint.data ∈ Report.data '' (P s) ∧
      ((H s).step i).prior.data ∈ Report.data '' (P s))
    (hv : Fixed.Source l a H v N) (hd : Fixed.Tests l a H v d r)
    (h₂ : ∀ᶠ s in l, Subword (t s).atoms (t s).q (t s).legs
      (fun x i => |coeff 0 ((t s).leg x i).f|) (2*B))
    (hi : ∀ i p, ∀ᶠ s in l, (t s).Individual (√(a s))⁻¹ i p (√(a s))⁻¹)
    (hb : 0 ≤ b) (hf : ∀ᶠ s in l, 0 ≤ F s ∧ 1 + F s ≤ exp (b * depth a D s))
    (ho : ∀ m, ∀ᶠ s in l, (t s).Observed (H s).law
      (fun x => Fixed.evaluate (a s) m ((v s).full x (H s).length)) m (F s)) :
    Comparison l a t D B :=
  ⟨h₂,hi,H,v,N,J,I,d,r,b,F,hv,hd,
    Sparse.of_reports hp hL hM hs hw hu ha hc he hv.length ht,hb,hf,ho⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration
