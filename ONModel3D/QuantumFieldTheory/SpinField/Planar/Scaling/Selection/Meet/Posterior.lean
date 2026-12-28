module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Posterior.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Posterior.Comparison

/-! Generate the actual letter series from the two original updates
and the first variations. The same series controls changes of base
and stationary meetings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Posterior

open Asymptotics Real Filter Finset
open scoped Topology

open Green Resolvent Trajectory

namespace Base

variable {ι E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ι} {a w δ : ι → ℝ} {n : ι → ℕ} {b : Base ι E F}
    {r : ι → FormalMultilinearSeries ℝ X (Sequence (E × F))} {D : F →L[ℝ] X}
    {v : ι → ℤ → E} {p : ι → ℤ → F} {y : ι → X}
    {A : E →L[ℝ] E} {B : E →L[ℝ] F} {C : F →L[ℝ] F} {P : E × F →L[ℝ] X}
    {ρ K : ℝ} {M : Mode (current A B) (nextLayer E C) P ρ K}

/-- Requirements on the second trajectory. The prescribed displacement
can come from true cylinder values even when the controlled reading
only agrees with those values to arbitrary order. -/
structure Visit (b : Base ι E F) (D : F →L[ℝ] X) (l : Filter ι)
    (a : ι → ℝ) (y : ι → X) (v : ι → ℤ → E) (p : ι → ℤ → F) : Prop where
  pin : ∀ k : ℕ, (fun s => D (p s 0 - b.law s 0) - y s) =O[l] fun s => a s ^ k
  potential : ∀ i : Position l a, Input l a (fun s => v s (i.val s))
  functional : ∀ i : Position l a, Input l a (fun s => p s (i.val s) - b.law s (i.val s))
  taylor : b.Taylor l a v p

/-- Choose one set of coefficients on the base side. The base side
alone fixes the origin of every adjacent step and all coefficients of
the detector columns. -/
theorem expansion [CompleteSpace E] [CompleteSpace F] [CompleteSpace X]
    (h : Right M) (hD : ∀ x, D (M.anchor x).2 = x)
    (hρ : 0 < ρ) (hK : 0 < K) (hL : ‖nextLayer E C‖ + ‖current A B‖ ≤ K)
    (hd : Tendsto δ l (𝓝 0))
    (he : ∀ᶠ s in l, 0 ≤ δ s ∧ ∀ i ∈ interval (n s),
      ‖C-baseline (b.posterior s i)‖ + (‖A-first (b.forward s i)‖ +
        ‖B-feedback (b.posterior s i) (b.law s (i+1))‖) ≤ δ s)
    (hQ : Mild l b.law) (hT : Growth l b.forward) (hU : Growth l b.posterior) :
    ∃ r : ι → FormalMultilinearSeries ℝ X (Sequence (E × F)),
      Growth l (fun s => layer (r s)) ∧ BoundedCoeff l (b.drift D r) ∧
      (∀ s, Path.origin (b.drift D r s) = D (b.law s 1) - D (b.law s 0)) ∧
      (∀ y : ι → X, ∀ m : ℕ, 1 ≤ m → ∀ᶠ s in l, D (jet r m y s 0).2 = y s) ∧
      ∀ (a : ι → ℝ) (y : ι → X) (v : ι → ℤ → E) (p : ι → ℤ → F),
        PositiveScale l a → Large l a n → (∀ᶠ s in l, ‖y s‖ ≤ a s) →
        b.Visit D l a y v p → b.Along l a r y v p := by
  have hc : ∀ᶠ s in l, 0 ≤ δ s ∧ Close (interval (n s)) (current A B) (nextLayer E C)
      (b.currentRow s) (b.nextRow s) (δ s) :=
    he.mono fun _ hs => ⟨hs.1,b.close hs.2⟩
  obtain ⟨r,hr,h₀,hc₀,hc₁⟩ := Posterior.centered (D := reading E D)
    h hD hρ hK hL hd hc (b.growth hQ hT hU) b.zero b.one
  refine ⟨r,hr,drift_bound hQ hr D,b.drift_origin D h₀,hc₀,?_⟩
  intro a y v p ha hn hy ht
  refine hc₁ a _ y ha hn hy ?_ (b.state_input ht.potential ht.functional)
    (b.updates ha hU ht.potential ht.functional ht.taylor)
  intro m
  refine (ht.pin (m+1)).trans (((scale_rate ha).pow (m+1)).congr_right ?_)
  intro s
  rw [rate_pow,one_mul,Nat.cast_add,Nat.cast_one]

variable {N J : ℕ}

/-- One-step difference of two actual visits, measured with separate
speed and detector errors. -/
theorem Along.step (h : b.Along l (scale y w J) r y v p)
    (hf : BoundedCoeff l (b.drift D r)) (hs : Small l y w)
    (hw : ∀ᶠ s in l, 0 < w s) (hN : 0 < N) (hJ : N ≤ J)
    {z₀ z₁ : ι → X}
    (h₀ : ∀ k : ℕ, (fun s => D (p s 0) - z₀ s) =O[l] fun s => scale y w J s ^ k)
    (h₁ : ∀ k : ℕ, (fun s => D (p s 1) - z₁ s) =O[l] fun s => scale y w J s ^ k)
    (k : ℕ) :
    (fun s => jet (b.drift D r) k y s - (z₁ s - z₀ s)) =O[l] error y w k N := by
  have ha := hs.positive hw (hN.trans_le hJ)
  have hb : Readout l y (scale y w J) (fun s => z₁ s - z₀ s) (b.drift D r) :=
    h.adjacent ha h₀ h₁
  exact hb.lower hf hs hJ k

/-- Specialize the same calculation to two readings of a stationary
law. No shifted coefficients are constructed at that law. -/
theorem Along.stationary {α : Type*} {t : ι → α} {T : α → α} {Z : α → X}
    (h : b.Along l (scale y w J) r y v p)
    (hf : BoundedCoeff l (b.drift D r)) (hs : Small l y w)
    (hw : ∀ᶠ s in l, 0 < w s) (hN : 0 < N) (hJ : N ≤ J)
    (ht : ∀ᶠ s in l, T (t s) = t s)
    (h₀ : ∀ k : ℕ, (fun s => D (p s 0) - Z (t s)) =O[l] fun s => scale y w J s ^ k)
    (h₁ : ∀ k : ℕ, (fun s => D (p s 1) - Z (T (t s))) =O[l] fun s => scale y w J s ^ k)
    (k : ℕ) : jet (b.drift D r) k y =O[l] error y w k N :=
  (h.mixed (hs.positive hw (hN.trans_le hJ)) ht h₀ h₁).drift hf hs hJ k

end Base

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Posterior
