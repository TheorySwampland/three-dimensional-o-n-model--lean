module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Exchange

/-! Passage from magnetic radial data on the underlying lattice
diagonal to the two continuum tests in Ir4. A zero insertion is first
detected on whole-lattice walls, then on the fourfold free wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

open Filter
open scoped Topology

/-- Whole-lattice and free tests taken at the same physical radii. -/
def full (L : ℕ → Row) (G : ℝ → ℝ) (H : Dipole)
    (r S z : ℕ → ℝ) (j i : ℕ) : ℝ :=
  z i * fullPrediction (L i).β ((L i).radius (64 * (((2 : ℝ)^j)⁻¹ * S i)))
    ((L i).probe G H (r i))

def back (L : ℕ → Row) (G : ℝ → ℝ) (H : Dipole)
    (r S z : ℕ → ℝ) (j i : ℕ) : ℝ :=
  z i * (L i).cost G H (r i) (((2 : ℝ)^j)⁻¹ * S i)

def doubled (L : ℕ → Row) (G : ℝ → ℝ) (H : Dipole)
    (r S z : ℕ → ℝ) (i : ℕ) : ℝ :=
  z i * (L i).cost G H (r i) (2*S i)

def measured (L : ℕ → Row) (G : ℝ → ℝ) (H A : Dipole)
    (r S z : ℕ → ℝ) (t : ℝ) (i : ℕ) : ℝ :=
  z i * covariance (L i).field G H A (r i) (t * S i)

/-- The two raw magnetic tests on a common limiting vector. The
doubled test reads its radial dilation. No single-line identity is
assumed on this vector. -/
def RadialVector (e α : ℝ) (F T : ℕ → ℝ) (M : ℕ → ℕ → ℝ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (B : Band E e α) (x : E), B.Reachable x ∧
    Tendsto F atTop (𝓝 (B.test x)) ∧ Tendsto T atTop (𝓝 (B.test (B.dilate x))) ∧
    (x = 0 → ∀ j, Tendsto (M j) atTop (𝓝 0))

/-- Ir8 (5), (8) and the whole-lattice part of (9) on fine enough
diagonals. The extra eventual event can retain any prescribed finite
magnetic tests of the current row. -/
def Recovery (L : ℕ → Row) (P : FieldLaw 2) (G d : ℝ → ℝ) (H A : Dipole) (α : ℝ) : Prop :=
  ∀ (r S z : ℕ → ℝ) (Q : FieldLaw 2) (Δ e : ℝ), Limit P G d S Q Δ e →
    (∀ i, 1 ≤ r i) → Tendsto (fun i => r i / S i) atTop (𝓝 0) → (∀ i, 0 < z i) →
    ∃ good : ℕ → ℕ → Prop, (∀ i, ∀ᶠ n in atTop, good i n) ∧
    ∀ v : ℕ → ℕ, (∀ i, good i (v i)) → Tendsto v atTop atTop →
      (∀ (j : ℕ) (b : ℝ), ((2:ℝ)^j)^(e+α) < b →
        ∀ᶠ i in atTop, back (L ∘ v) G H r S z j i < b) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Exchange Δ (doubled (L ∘ v) G H r S z ∘ φ)
          (fun j => back (L ∘ v) G H r S z j ∘ φ) (fun j => full (L ∘ v) G H r S z j ∘ φ) ∧
        RadialVector e α (measured (L ∘ v) G H A r S z 1 ∘ φ)
          (measured (L ∘ v) G H A r S z 2 ∘ φ) (fun j => full (L ∘ v) G H r S z j ∘ φ)

variable {L : ℕ → Row} {P : FieldLaw 2} {G d : ℝ → ℝ} {H A : Dipole} {α D : ℝ}

/-- Construct the continuum projection by selecting meshes at which
all the desired normalized readings are simultaneously accurate. -/
theorem Recovery.projection (h : Recovery L P G d H A α)
    (hα : 0 < α) (hm : Initial L G H D)
    (hl : HasFieldLimit atTop (fun i => (L i).field) P)
    (ht : Transfer P G d (wallCost L G H) α) :
    Projection P G d (wallCost L G H) H A α := by
  intro r S z Q Δ e hq hx
  obtain ⟨_, _, _, hgap⟩ := ht
  have henergy := (hgap S Q Δ e hq).1
  obtain ⟨good, hg, hh⟩ := h r S z Q Δ e hq hx.inner hx.support hx.positive
  obtain ⟨v, hv, hd⟩ := hm.diagonal hl A hq.large hx hg
  obtain ⟨φ, hφ, he, E, hE, hE', B, x, hreach, h1, h2, h0⟩ := hh v hv hd.large hd.back
  obtain ⟨hu, hw, hz⟩ := hreach.read hα
  rw [hu] at h1
  rw [hw] at h2
  have hp := hφ.tendsto_atTop
  refine ⟨φ, B.test B.singlet, B.coefficient x, hφ, B.positive, ?_, ?_, fun hb => ?_⟩
  · have htest := h1.sub (hd.here.comp hp)
    simpa only [measured, Function.comp_def, one_mul, sub_sub_cancel, sub_zero] using htest
  · have htest := h2.sub (hd.twice.comp hp)
    simpa only [measured, Function.comp_def, sub_sub_cancel, sub_zero] using htest
  · have ht := he.vanish (show e + α < 4 * Δ by linarith only [henergy, hα])
      (fun i => mul_nonneg (hx.positive _).le ((L (v (φ i))).cost_nonneg ..))
      (fun j i => mul_nonneg (hx.positive _).le ((L (v (φ i))).cost_nonneg ..))
      (fun j b hj => hp.eventually (hd.back j b hj)) (h0 (hz hb))
    have htest := ht.sub (hd.worst.comp hp)
    simpa only [doubled, Function.comp_def, sub_sub_cancel, sub_zero] using htest

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared
