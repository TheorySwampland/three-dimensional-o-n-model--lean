module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Exact.Pair
import Mathlib.Tactic.Positivity

/-! Finite detector coefficients preserve locality, centering, and the canonical physical representative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent

open Selection.Speed.Depth.Radial.Magnetic.Actual
open Filter Finset Reference MeasureTheory
open Meet (PositiveScale window)
open Meet.Reading (positive Hilbert)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays advance)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects average Route)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Adjacent ValidStep)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Relative (variation)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Update (Layers Invariant)
open Residual (slice after Rep)
open scoped Classical RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2
local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A} {r : Route A (Word A m)}
    {μ : Schedule} {ν : ProbabilityMeasure Ω} {hc : Meet.Mixing.Interior K}
    {κ δ η ε : ℝ} {hκ : 0 < κ} {l : Filter ℕ} {y : ℕ → ℝ} {S : ℕ → ℕ}
    {p q : Time → Letters A} {hp : ∀ i, Lower (p i) κ} {hq : ∀ i, Lower (q i) κ}
    {hh : ∀ i, Homogeneous (q i)} {V : Time → Layers A} {N : ℕ} {D : Detector A X}
    {hN : D.sites ⊆ box N} {hs : ∀ s, N ≤ S s}

open Residual (scale_slice on_slice time_limit absorb_nat)
open Reverse (Cost)

variable {H : Time → Layers A} {F : ∀ s : Time, Reverse.Row A (S s.1)}
    {T : ∀ s : Time, Update.Power.Pair A (S s.1)} {k j n : ℕ} {B : ℝ}


open Actual.Polynomial (Converges)
open Exact (Local Normal Paired Evolves term total)
open Actual.Stream (fieldError)
open Actual.Overlap (Setting)
open Chain.Scale.Report.Gain.Carrier.Tier (zeroMean_decays)
open Actual.Update.Ring (input)
variable {I : Type} [Fintype I] {Z : I → Time → Layers A} {a : I → ℕ → ℝ}

def blend (a : I → ℕ → ℝ) (Z : I → Time → Layers A) (s : Time) : Layers A :=
  ∑ i, a i s.1 • Z i s

omit [Nonempty A] in
theorem blend_sum (h : ∀ i, Local l y q n (Z i)) (hB : 0 < B) (a : I → ℕ → ℝ) :
    ∀ᶠ s in slice l y B,
      summed (q s) (blend a Z s) = ∑ i, a i s.1 • summed (q s) (Z i s) := by
  choose d hd ht using fun i => h i 2 le_rfl B hB
  filter_upwards [eventually_all.mpr ht] with s hs
  exact Converges.sum (fun i => Converges.layers (hd i) (hs i)) (fun i => a i s.1)

omit [Nonempty A] in
theorem blend_local [Nonempty I] (hy : PositiveScale l y) (ha : ∀ i, Bounded l (a i))
    (h : ∀ i, Local l y q (n+1) (Z i)) : Local l y q n (blend a Z) := by
  intro k hk B hB
  choose d hd ht using fun i => h i k hk B hB
  choose C _ hu using ha
  obtain ⟨i,_,hi⟩ := exists_min_image univ d univ_nonempty
  have hp := scale_slice hy B
  refine ⟨d i,hd i,?_⟩
  filter_upwards [eventually_all.mpr ht,(time_limit l y B).eventually (eventually_all.mpr hu),
    hp.pos,absorb_nat hp (Nat.lt_succ_self n) (∑ i, C i)] with s hs hu hp he
  rw [sum_mul] at he
  refine (Decays.sum (S := univ) (D := fun j => C j*y s.1^(n+1))
    (f := fun j => a j s.1 • Z j s) (d := d i) ?_ (by omega : 1 ≤ k)).mono le_rfl le_rfl he
  intro j hj
  exact ((hs j).scale _).mono le_rfl (hi j hj) (mul_le_mul_of_nonneg_right (hu j) (by positivity))

omit [Nonempty A] in
theorem blend_normal (h : ∀ i, Local l y q n (Z i)) (hn : ∀ i, Normal β hκ l y hq (Z i))
    (a : I → ℕ → ℝ) : Normal β hκ l y hq (blend a Z) := by
  intro B hB
  filter_upwards [eventually_all.mpr (fun i => hn i B hB),blend_sum h hB a] with s hn he
  rw [he]
  refine ⟨Jet.symmetric_sum (fun i _ => Jet.symmetric_scale (hn i).1 _),?_,?_⟩
  · unfold Actual.Physical.Centered
    rw [inner_sum]
    exact sum_eq_zero fun i _ => by
      have hz := (hn i).2.1
      unfold Actual.Physical.Centered at hz
      rw [real_inner_smul_right,hz,mul_zero]
  rw [map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,(hn i).2.2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent
end
