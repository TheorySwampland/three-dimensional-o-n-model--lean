module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Translation

/-! Restrict a translated box estimate to an arbitrary finite test, preserving the coefficient and its normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

open Filter Finset Real WordJet PowerSeries Critical Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open StatisticalMechanics (move)
open Actual.Lattice (Close Compatible)
open TreeJet (late)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {l L : Filter ℕ} {N T j : ℕ → ℕ}
    {U : ℤ → Reference.Expansion ℕ A X}

open Actual.Lattice (read w)
open Meet (window)
variable {S : Finset Site} {i : ℤ} {s k B d : ℕ} {x : X} {v : Site} {M : ℝ}

theorem origin (f : (↥S → A) → ℝ) :
    Actual.Lattice.read (U i) s k x 0 f = coeff k (Profile.test U s i f x) := by
  have aux (V : Finset Site) (h : StatisticalMechanics.move 0 S ⊆ V) (e : V = S) :
      (∑ y, f (crop h y) * U i V y s k (fun _ => x)) =
        coeff k (Profile.test U s i f x) := by
    subst V
    simp only [Profile.test,map_sum,coeff_C_mul,Profile.ray,coeff_mk]
    refine sum_congr rfl fun y _ => ?_
    have h₀ : crop h y = y := funext fun r => congrArg y (Subtype.ext (zero_add r.val))
    rw [h₀]
  refine aux _ Subset.rfl ?_
  ext y
  simp

theorem translated (hU : Compatible (U i)) {n : ℕ} (hs : S ⊆ box n)
    (h : ∀ f : (↥(box n) → A) → ℝ, (∀ z, |f z| ≤ 1) → |Actual.Lattice.w (U i) s k x v f| ≤ M)
    (f : (↥S → A) → ℝ) (hf : ∀ z, |f z| ≤ 1) :
    |coeff k (Profile.test U s i f x - Profile.test U s i
      (fun y : ↥(StatisticalMechanics.move v S) → A =>
        f (crop (z := v) (W := S) Subset.rfl y)) x)| ≤ M := by
  have h₀ : StatisticalMechanics.move 0 S ⊆ box n := by
    intro y hy
    exact hs (by simpa using
      (StatisticalMechanics.mem_move (Λ := S) 0 y).mp (by simpa using hy))
  have he := h (f ∘ crop h₀) (fun z => hf _)
  rw [hU.sub,add_zero,origin] at he
  rw [map_sub,abs_sub_comm]
  simpa only [Profile.test,map_sum,coeff_C_mul,Profile.ray,coeff_mk,Actual.Lattice.read] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
