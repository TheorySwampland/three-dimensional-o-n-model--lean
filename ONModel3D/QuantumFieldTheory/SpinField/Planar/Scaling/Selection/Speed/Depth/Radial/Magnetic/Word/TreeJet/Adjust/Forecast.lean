module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust.Calibrate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Observe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pass the clipped derivative bounds to the actual calibrated thick ring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {k j d : ℕ} {r C₀ δ y H : ℝ} {v : Direction}

open Critical
open Reference (Channel)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Entry (Output sample)
open Signal (Mark)


open Reference (Expansion)
open Survey (Index)
variable {A ι X : Type} [Fintype A] {S : Finset Site} {m : ℕ}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (K : Channel (width m) A) (Y Z : Mark → Entry.Ring)
    (z : Fin 2 → A → ℝ) {E : ℤ → Expansion ℕ A X} {s : ℕ} {n : ℤ} (x : X)
    (g : ι → ∀ a, Output A (Z a) → ℝ)
    {w : List Mark} (hb : Baseline E s n) (l : Index w → ι)
    (hz : ∀ i : Index w, Entry.support K (Z (w.get i)) ⊆ S)
    (hy : ∀ i : Index w, Entry.support K (Y (w.get i)) ⊆ S)
    {η B D c : ℝ} {U : Index w → Set Site}
local notation "Q" => table hb S x
local notation "T" => fun i => sample K (Z (w.get i)) (hz i)
local notation "R" => fun i => sample K (Y (w.get i)) (hy i)
local notation "f" => fun a => Leaf.forecast K Y z E s n x a k r C₀ δ
local notation "f₁" => fun i => f (w.get i)
local notation "g₁" => fun i => g (l i) (w.get i)
local notation "v₁" => fun i => coeff 0 ∘ Leaf.raw K Y z E s n x (w.get i)
local notation "G" => Profile.test E s n

theorem single [Nonempty A] (a : Mark) (u : ι) (h₀ : 1 ≤ C₀) (hd : 0 ≤ δ)
    (hu : δ ≤ 1/2) (o : Output A (Z a)) :
    testNorm k r (adjust (Q) K Y Z f g k r δ u a o - C (g u a o)) ≤ δ*(8*C₀+1) := by
  have h (i) : testNorm k r (f a i) ≤ 2*C₀ := by
    have he := map_add_le_add (testNorm k r) (f a i - C (coeff 0 (f a i))) (C (coeff 0 (f a i)))
    rw [sub_add_cancel] at he
    have hh : testNorm k r (C (coeff 0 (f a i))) ≤ C₀ := by
      rw [testNorm,radius_C,realNorm_eq]
      exact Leaf.zero (zero_le_one.trans h₀)
    exact he.trans ((add_le_add (Leaf.higher hd) hh).trans (by linarith))
  have h₂ : 0 ≤ 2*C₀ := by linarith
  exact (small (Q) K Y Z f g u (a := a) hd hu (fun _ => Leaf.higher hd) h h₂ o).trans_eq (by ring)

theorem calibration (ho : Leaf.Observed K Y z x w hb hy k r C₀ δ c B j)
    (h₀ : 0 ≤ C₀) (hD : 1 ≤ D) (hC : C₀ ≤ D) (hd : 0 ≤ δ)
    (hη : exp (-c*j) * B ≤ η) (hg : ∀ i o, |g₁ i o| ≤ D)
    (ht : ∀ i, ∑ o, (Q).charge (T i) o *
      |(Q).average (T i) (R i) (v₁ i) o - g₁ i o| ≤ η) :
    SensorData (Q) T R k r δ D η f₁ v₁ g₁ :=
  ⟨hD,fun _ _ => (Leaf.zero h₀).trans hC,fun _ _ => Leaf.higher hd,hg,
    fun i => (ho.2 i).trans hη,ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust
end
