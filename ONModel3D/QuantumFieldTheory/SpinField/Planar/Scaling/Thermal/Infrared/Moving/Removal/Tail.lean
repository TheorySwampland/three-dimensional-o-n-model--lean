module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Removal.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Removal.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion.Lift
import Mathlib.Tactic.Positivity

/-! A fixed-depth envelope controls the error made by truncating
an unbounded product of magnetic measurements before taking a limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Removal

open Filter
open scoped Topology InnerProductSpace

open Critical Critical.Interaction MeasureTheory QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress (magneticExtension)
open Stress.Insertion.Radial (flow)
open Stress.Multiple.Expansion.Window (width)
open Planar.Recovery.Layer.Match.Sphere (rev)

variable {S : LatticeFamily} {b : ℕ → Length.Band} {a z : ℕ → Spacing} {Δ : ℝ}
  {L : ℕ → Infrared.Row} {G : ℝ → ℝ} {H : Dipole} {r u w : ℕ → ℝ}
  {Y : FieldLaw 2} {K : Kernel 2} {μ : FieldLaw 2}

open Stress.Multiple.Expansion.Window (Block)
open Correlation (tick)
variable {p C M E : ℝ} {n : ℕ} {P : Block}

/-- A fixed second moment suffices for the clipping tail. -/
theorem clipped_loss (π : ProbabilityMeasure (SpinConfiguration 2)) (Z : Observable)
    {T : ℝ} (ht : 0 < T) :
    (∫ σ, |(clipped T Z - Z : Observable) σ| ∂π.toMeasure) ≤
      (∫ σ, Z σ ^ 2 ∂π.toMeasure) / T := by
  have hs := (Z.continuous.pow 2).integrable_of_hasCompactSupport (μ := π.toMeasure)
    (.of_compactSpace _)
  rw [← integral_div]
  refine integral_mono (((clipped T Z - Z : Observable).continuous.abs).integrable_of_hasCompactSupport
    (.of_compactSpace _)) (hs.div_const _) fun σ => ?_
  rw [ContinuousMap.sub_apply,abs_sub_comm]
  exact clip_price ht _

def amount (hS : IsRawField S) (Δ : ℝ) (a z : ℕ → Spacing) (j i : ℕ) (P : Block) :=
  sample hS (scaledMesh (beat j) (a i)) (scaledUnit Δ (beat j) (z i)) (word P)

def response (hS : IsRawField S) (Δ : ℝ) (a z : ℕ → Spacing) (L : ℕ → Infrared.Row)
    (G : ℝ → ℝ) (H : Dipole) (r w : ℕ → ℝ) (P : Block) (j i : ℕ) :=
  Infrared.pairing (L i).state (source L G H r w i) (amount hS Δ a z j i P)

theorem tail (hS : IsRawField S) (h : Reheat.Realization S b a z Y) (hs : Scales Y Δ)
    (ha : Aligned L b a u) (hb : ∀ i, (L i).β = (b i).val)
    (ht : Expansion.Trial L G H r u w Δ p C M E n) (hC : 0 < C)
    (hp : Remote P) (j : ℕ) :
    ∃ D > (0:ℝ), ∀ᶠ i in atTop, ∀ T : ℝ, ∀ hT : 0 < T,
      |form hS Δ a z L G H r w j i (hp.cut hT) -
        response hS Δ a z L G H r w P j i| ≤ D/T := by
  obtain ⟨A,hA,hf⟩ := uniform hS (scale h hS hs (beat j)) hp.compact
  obtain ⟨U,hU,hg⟩ := transfer ha ht hC j
  refine ⟨U*A,by positivity,?_⟩
  filter_upwards [hf,hg] with i hf' hg' T hT
  let Z := amount hS Δ a z j i P
  let X := source L G H r w i
  have he : pulse hS Δ a z j i (hp.cut hT) = clipped T Z :=
    hp.cut_observe hS _ _ hT
  change |linearPair (L i).state X (pulse hS Δ a z j i (hp.cut hT)) -
    linearPair (L i).state X Z| ≤ _
  rw [he,← map_sub,mul_div_assoc]
  refine hg' (clipped T Z - Z) _ (by positivity) ?_
  filter_upwards [room hp (scaledMesh (beat j) (a i))] with k hk
  have hz : DependsOn Z (covered a j i k : Set Site) :=
    depends hp hS _ _ (fun t ht l => hk t ht l)
  constructor
  · intro σ τ h'
    exact congrArg (fun v => Stress.Fixed.Construction.Trim.clip T v - v) (hz h')
  rw [hb]
  refine (clipped_loss _ _ hT).trans (div_le_div_of_nonneg_right (hf' _ ?_) hT.le)
  intro t ht l
  exact Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Cut.box_subset
    ((Nat.mul_le_mul_right _ (by decide : 4 ≤ 8)).trans (width_gap a j i))) (hk t ht l)

theorem lift (hS : IsRawField S) (h : Reheat.Realization S b a z Y) (hs : Scales Y Δ)
    (g : Chart μ K Δ) (ha : Aligned L b a u) (hb : ∀ i, (L i).β = (b i).val)
    (ht : Expansion.Trial L G H r u w Δ p C M E n) (hC : 0 < C) (hp : Remote P) :
    Expansion.Lift g.image (form hS Δ a z L G H r w) (response hS Δ a z L G H r w P)
      (Stress.Shear.Net.Window.radial K Δ (P.invert Δ)) := by
  intro j ε he
  obtain ⟨D,hD,hd⟩ := tail hS h hs ha hb ht hC hp j
  obtain ⟨T,hT,hh,hj⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((hp.close g he).and (eventually_gt_atTop (D/ε)))).exists
  refine ⟨hp.cut hT,hh hT,hd.mono fun i hi => (hi T hT).trans_lt ?_⟩
  exact (div_lt_iff₀ hT).mpr ((div_lt_iff₀ he).mp hj |>.trans_eq (mul_comm ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Removal
end
