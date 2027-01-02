module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm.Uniform
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Positivity

/-! Invert at the moving origin, which is independent of the truncation
degree. The signed origins converge uniformly on the retained window,
so one constant bounds the full inverse of the degree-zero pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection

open Filter Finset Network
open Network.Flow (Frame Wide Tuning)
open Network.Flow.Joint.Density (bridgeMatrix)
open scoped Classical Topology _root_.Ring

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ : Type} {F : Frame κ}
open Asymptotics Meet Selection.Path Selection.Path.Series
open Meet.Resolvent (Sequence)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Filter ℕ} {w J : ℕ → ℝ}
    (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    {p : Family ℕ X (Table.Map F.Tone)}
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r : ℕ} {N : Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    (B : F.Solvable ι N r o V)
variable (u : Wide)

open WordJet PowerSeries
open Meet.Graph (Entries)

theorem inverse_zero (hp : F.Paid N F.bound) (l : ℕ) (θ : X → ℤ → Table.Map F.Tone)
    (x : X) (i j : κ) :
    coeff 0 (inverse B u l θ x i j) =
      Flow.entry i j ((rawGram F (byPeriod o u l (θ 0)))⁻¹ʳ) := by
  rw [inverse,Matrix.of_apply,coeff_jet,jetValue,iteratedFDeriv_zero_apply]
  simpa only [Nat.factorial_zero,Nat.cast_one,inv_one,one_smul,rawGram] using gram_form B u hp l (θ 0) i j

theorem diagonal_bound (hw : PositiveScale g w) (hJ : Depth.Common g w J)
    (hn : (fun s => w (s+1)) =O[g] w) (hp : F.Paid N F.bound)
    (ho : Tendsto (fun s => origin (p s)) g (𝓝 (F.slice o u.width))) (b : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ s in g, ∀ l < 2 * depth w b s, ∀ n (x : X),
      Entries realNorm ((inverse B u l (Lag.Clock.sample R p s n) x).map (coeff 0)) K := by
  let A := fun z : ℕ × ℕ =>
    rawGram F (byPeriod o u z.2 (Lag.Clock.sample R p z.1 0 0))
  let K := ∑ i, ∑ j, (|Flow.entry i j ((rawGram F V)⁻¹ʳ)| + 1)
  have hi : AnalyticAt ℝ Ring.inverse (rawGram F V) := by
    obtain ⟨a,ha⟩ := gram_unit B hp
    exact ha ▸ analyticAt_inverse a
  have ht : Tendsto (fun z => (A z)⁻¹ʳ) (along g w b) (𝓝 ((rawGram F V)⁻¹ʳ)) :=
    hi.continuousAt.tendsto.comp (gram_limit R B u hw hJ hn ho b)
  have hh : ∀ᶠ z in along g w b, ∀ i j, |Flow.entry i j ((A z)⁻¹ʳ)| ≤ K := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have hc := ((Flow.entry i j).continuous.continuousAt.tendsto.comp ht).abs
    apply hc.eventually (ge_mem_nhds ?_)
    exact lt_of_lt_of_le (lt_add_one _) ((single_le_sum
      (f := fun r => |Flow.entry i r ((rawGram F V)⁻¹ʳ)| + 1) (fun _ _ => by positivity)
      (mem_univ j)).trans (single_le_sum (f := fun r => ∑ c,
        (|Flow.entry r c ((rawGram F V)⁻¹ʳ)| + 1)) (fun _ _ => by positivity) (mem_univ i)))
  refine ⟨K,by unfold K; positivity,?_⟩
  filter_upwards [along_iff.mp hh] with s hs l hl n x i j
  have he : Lag.Clock.sample R p s n 0 = Lag.Clock.sample R p s 0 0 := by
    funext t
    rw [sample_origin,sample_origin]
  rw [Matrix.map_apply,realNorm_eq,inverse_zero B u hp,he]
  exact hs l hl i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection
end
