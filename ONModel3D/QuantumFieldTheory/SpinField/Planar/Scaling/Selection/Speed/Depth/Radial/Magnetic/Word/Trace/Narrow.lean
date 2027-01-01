module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Trace.Source

/-! A narrower portion of the trajectory leaves room for every fixed number of observation layers, including both look-ahead levels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Trace

open Critical Reference Finset Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Magnetic.Word.Latent (Consistent)
open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Track (Long)
open Magnetic.Word.Random (Kernel)
open Meet (PositiveScale window depth)
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ}
    {K : Channel (width m) A} {U : ℤ → Reference.Expansion ℕ A X}
    {p z : ℕ → ℤ → Letters A} {l L : Filter ℕ} {T N j : ℕ → ℕ}

open Asymptotics

def Narrow (l : Filter ℕ) (N T : ℕ → ℕ) : Prop :=
  (fun s => (N s:ℝ)) =o[l] fun s => (T s:ℝ)

theorem Narrow.long (h : Narrow l N T) (hl : L ≤ l)
    (hj : Tendsto j L atTop) (hn : ∀ᶠ s in L, j s ≤ N s) : Long L j T := by
  intro B
  have hb : 0 < ((B+2:ℕ):ℝ) := by positivity
  filter_upwards [hj.eventually_ge_atTop 1,hn,
    ((show (fun s => (N s:ℝ)) =o[l] fun s => (T s:ℝ) from h).bound
      (inv_pos.mpr hb)).filter_mono hl] with s hs h₁ h₂
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (Nat.cast_nonneg _),
    le_inv_mul_iff₀ hb,← Nat.cast_mul,Nat.cast_le] at h₂
  refine le_trans ?_ ((Nat.mul_le_mul_left _ h₁).trans h₂)
  rw [add_mul]
  omega

theorem uniform {P : ℕ → ℕ → Prop}
    (h : ∀ L ≤ l, ∀ j : ℕ → ℕ, Tendsto j L atTop → (∀ᶠ s in L, j s ≤ N s) →
      ∀ᶠ s in L, P s (j s)) : ∃ D, ∀ᶠ s in l, ∀ i ∈ Icc D (N s), P s i :=
  Probe.uniform (P := fun _ => P) (fun _ _ _ _ _ => id)
    (fun L hl j hj hn => ⟨0,h L hl j hj hn⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Trace
end
