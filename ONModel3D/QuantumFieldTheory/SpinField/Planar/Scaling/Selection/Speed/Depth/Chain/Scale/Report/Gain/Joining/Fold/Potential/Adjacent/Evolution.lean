module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Linear
import Mathlib.Tactic.Positivity

/-! Preserve the full physical evolution under a finite linear combination which is constant across each time panel. -/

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
open Actual.Update.Power (centralMap center)
open Actual.Update (vary)
open Actual.Update.Ring (input_le)

theorem blend_error (hy : PositiveScale l y)
    (h : ∀ i, Local l y q n (Z i)) (hB : 0 < B) (a : I → ℕ → ℝ) :
    ∀ᶠ s in slice l y B, ∀ ht : K.push (q s) = q (after s),
      fieldError hh hκ hq (blend a Z) s ht =
        ∑ i, a i s.1 • fieldError hh hκ hq (Z i) s ht := by
  filter_upwards [blend_sum h hB a,(Residual.next_slice hy B).eventually
    (blend_sum h (by positivity : 0 < B+1) a)] with s hu hv ht
  rw [fieldError,hv,hu,map_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [fieldError,smul_sub,map_smul]; rfl

theorem blend_evolves [Nonempty I] (h : Setting ν δ hc β l y q S) (he : Screen ν δ)
    (hH : Local l y q 6 H) (hZ : ∀ i, Local l y q n (Z i)) (ha : ∀ i, Bounded l (a i))
    (hV : ∀ i, Evolves hc hκ l y hq hh N (j+1) H (Z i)) :
    Evolves hc hκ l y hq hh N j H (blend a Z) := by
  intro k hk B hB
  choose d hd ht using fun i => hV i k hk B hB
  choose C _ hu using ha
  obtain ⟨i,_,hi⟩ := exists_min_image univ d univ_nonempty
  have hp := scale_slice h.positive B
  refine ⟨d i,hd i,?_⟩
  filter_upwards [eventually_all.mpr ht,(time_limit l y B).eventually (eventually_all.mpr hu),
    hp.pos,absorb_nat hp (Nat.lt_succ_self j) (∑ i, C i),
    blend_error (K := K) (hh := hh) (hκ := hκ) (hq := hq) h.positive hZ hB a,
    blend_total (hκ := hκ) (hq := hq) h he hH hZ hB a N] with s hs hu hp he hu₁ hu₂ ht
  rw [hu₁ ht,hu₂,← sum_sub_distrib]
  simp only [← smul_sub]
  have h₀ := Source.Bound.sum (by omega : 1 ≤ k) (hd i) (S := univ)
    fun a' ha' => (((hs a' ht).scale (a a' s.1)).mono le_rfl (hi a' ha') le_rfl)
  refine h₀.mono le_rfl le_rfl (le_trans ?_ he)
  rw [sum_mul]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hu j) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent
end
