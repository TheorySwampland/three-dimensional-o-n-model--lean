module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Reading
import Mathlib.Analysis.Analytic.Constructions

/-! A single diagonal expansion gives the unprojected arm and both Gram
identities at once. All three use exactly the same signed samples. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection

open Filter Finset Network
open Network.Flow (Frame Wide Tuning)
open Network.Flow.Joint.Density (bridgeMatrix)
open scoped Classical Topology Ring

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ : Type} {F : Frame κ}
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r : ℕ} {N : Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    (B : F.Solvable ι N r o V)
variable (u : Wide) (hp : F.Paid N F.bound) (θ : X → ℤ → Table.Map F.Tone) (l : ℕ)
    (hθ : ∀ t, AnalyticAt ℝ (fun z => θ z t) 0)
    (hG : IsUnit (rawGram F (byPeriod o u l (θ 0))))

include hp hθ hG

theorem inverse_analytic (i j : κ) :
    AnalyticAt ℝ (fun z => B.twin.form (byPeriod o u l (θ z)) (i,j)) 0 := by
  let A := fun z => rawGram F (byPeriod o u l (θ z))
  have ha : AnalyticAt ℝ A 0 := gram_analytic F _ 0 (read_analytic o u l hθ)
  have hi : AnalyticAt ℝ Ring.inverse (A 0) := by
    obtain ⟨a,he⟩ := hG
    change AnalyticAt ℝ Ring.inverse (rawGram F (byPeriod o u l (θ 0)))
    exact he ▸ analyticAt_inverse a
  have hh : (fun z => B.twin.form (byPeriod o u l (θ z)) (i,j)) =
      fun z => Flow.entry i j ((A z)⁻¹ʳ) := funext fun z => gram_form B u hp l (θ z) i j
  rw [hh]
  exact ((Flow.entry i j).analyticAt _).comp (hi.comp ha)

theorem timed_analytic (a c : κ) :
    AnalyticAt ℝ (timed B u l a c ∘ θ) 0 := by
  let A := fun z => byPeriod o u l (θ z)
  exact analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun i _ =>
    (matrix_analytic F A 0 (read_analytic o u l hθ) (l+1) a i).mul
      (inverse_analytic B u hp θ l hθ hG i c))

theorem system (x : X) :
    bridgeMatrix F (words o u l θ x) 0 * inverse B u l θ x = 1 ∧
    inverse B u l θ x * bridgeMatrix F (words o u l θ x) 0 = 1 ∧
    ∀ a c, jet (timed B u l a c ∘ θ) x = (F.ratio.val^3)^(l+1) •
      (bridgeMatrix F (words o u l θ x) (l+1) * inverse B u l θ x) a c := by
  let A := fun z => byPeriod o u l (θ z)
  have ha : AnalyticAt ℝ (fun z => rawGram F (A z)) 0 :=
    gram_analytic F A 0 (read_analytic o u l hθ)
  have hg := capture_inverse ha hG x
  unfold A at hg
  rw [timed_gram o u θ l hθ,timed_inverse B u hp] at hg
  refine ⟨hg.1,hg.2,fun a c => ?_⟩
  let f (i : κ) (z : X) := bridgeMatrix F (A z) (l+1) a i
  let d (i : κ) (z : X) := B.twin.form (A z) (i,c)
  have hf (i) : AnalyticAt ℝ (f i) 0 := matrix_analytic F A 0 (read_analytic o u l hθ) _ _ _
  have hd (i) : AnalyticAt ℝ (d i) 0 := inverse_analytic B u hp θ l hθ hG _ _
  have ht := fun i => (hf i).mul (hd i)
  have hs : AnalyticAt ℝ (fun z => ∑ i, f i z * d i z) 0 :=
    Finset.analyticAt_fun_sum _ fun i _ => ht i
  change jet (fun z => (F.ratio.val^3)^(l+1) * ∑ i, f i z * d i z) x = _
  rw [jet_scale _ hs,jet_sum (F := fun i z => f i z * d i z) ht,Matrix.mul_apply]
  refine congrArg (_ • ·) (sum_congr rfl fun i _ => ?_)
  rw [jet_mul (hf i) (hd i)]
  exact congrArg (· * jet (d i) x) (read_matrix o u l hθ x (l+1) a i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection
end
