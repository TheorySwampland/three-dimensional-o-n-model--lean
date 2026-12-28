module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative.Prior

/-! A screened prediction can be integrated against either posterior
wall law. Comparing the two laws leaves a single matched moment at
each endpoint of the comparison. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative

open MeasureTheory StatisticalMechanics Finset
open NonGaussian (betaChi)
open Ramp Ramp.Budget.Trial
open Ramp.Budget.Trial.Magnetic (Sample Tag On fill)
open Ramp.Budget.Trial.Substitute (Frame Screen)
open Stress.Fixed.Construction.Displacement.Report
open StatisticalMechanics.LayerBridge.Exterior (read)

variable {ν : Ramp.Channel.State} {X : ℝ} {U J P Z V : Finset Site} {D : Finset White.Tag}
    {A : Finset Tag} {f : Ramp.Channel.Field → ℝ} {T : ℝ}

open StatisticalMechanics.LayerBridge.Exterior (continuous_read)
open UniqueCFT.Entropy (cmi)
open Magnetic (old labels)

private theorem by_reading (hf : Continuous f) (hl : DependsOn f (V : Set Site))
    (hv : V ⊆ U \ J) (ν : Ramp.Channel.State) (X : ℝ) (D : Finset White.Tag)
    (A : Finset Tag) (p : Sample) :
    forecast ν X U J D A f p =
      ∫ e, Magnetic.nextDensity ν X U J D A p V e * f (fillRegion V p.1.1 e) ∂reference 2 V := by
  let g := fun e => f (fillRegion V p.1.1 e)
  have hg : Continuous g := hf.comp (continuous_fill V p.1.1)
  have he : f = fun σ => g (read V σ) := by
    funext σ
    exact hl fun i hi => by simp [fillRegion,LayerBridge.Exterior.read,show i ∈ V from hi]
  refine Eq.trans ?_ (Magnetic.integral_reading ν X D A p hv hg)
  rw [Magnetic.reading, integral_map_of_stronglyMeasurable (continuous_read V).measurable
    hg.stronglyMeasurable]
  exact congrArg (fun F => ∫ σ, F σ ∂(Magnetic.state ν X U J D A p).toMeasure) he

theorem agreement (s : Frame ν U P J Z D A) (w : Screen U P Z A)
    (hv : V ⊆ U \ (J ∪ Z ∪ P)) (hi : V ⊆ w.V)
    (hf : Continuous f) (hl : DependsOn f (V : Set Site)) (X : ℝ) :
    ∀ᵐ p ∂Magnetic.law ν X A, ∀ᵐ z ∂reference 2 Z,
      forecast ν X U (J ∪ P ∪ Z) D A f (fill Z (p,z)) =
        forecast ν X U (J ∪ Z) D A f (fill Z (p,z)) := by
  have hx : V ⊆ U \ (J ∪ P ∪ Z) := by rwa [show J ∪ P ∪ Z = J ∪ Z ∪ P by ac_rfl]
  have hy : V ⊆ U \ (J ∪ Z) :=
    hv.trans (sdiff_subset_sdiff (Subset.refl _) subset_union_left)
  filter_upwards [s.same_density w X hv hi] with p hp
  filter_upwards [hp] with z hz
  rw [by_reading hf hl hx,by_reading hf hl hy,hz]

theorem wall_bound (s : Frame ν U P J Z D A) (w : Screen U P Z A)
    (hv : V ⊆ U \ (J ∪ Z ∪ P)) (hi : V ⊆ w.V)
    (hf : Continuous f) (hl : DependsOn f (V : Set Site))
    (ht : 0 < T) (X : ℝ) (n : ℕ) :
    let μ := Magnetic.law ν X A
    let F := fun L => forecast ν X U L D A f
    let I := cmi (Magnetic.localH ν X U) (old (truth P)) (labels (White.labels J D) A)
      (old (truth Z))
    (∫ p, (F (J ∪ P) p - F J p)^2 ∂μ) ≤ 4*T * I + 2/T^n *
      ((∫ p, F (J ∪ P ∪ Z) p^(2*(n+1)) ∂μ) + ∫ p, F (J ∪ Z) p^(2*(n+1)) ∂μ) := by
  intro μ F I
  have hu : DependsOn f (U : Set Site) := by
    intro a b h
    exact hl fun i hx => h i (mem_sdiff.mp (hv hx)).1
  obtain ⟨ha,ea⟩ := forecast_average s.after hf hu X (2*(n+1))
  obtain ⟨hb,eb⟩ := forecast_average s.before hf hu X (2*(n+1))
  obtain ⟨hc,ec⟩ := Magnetic.cmi_divergence s.before.window X s.target s.history
    s.before.white s.before.trial s.after.next
  unfold I F μ
  rw [Magnetic.local_cmi ν X (Magnetic.inside_truth.mpr s.target)
    (Magnetic.inside_record s.history s.before.white s.before.trial)
    (Magnetic.inside_truth.mpr w.wall),ec,← ea,← eb,
    ← integral_add' ha hb,← integral_const_mul,← integral_const_mul,
    ← integral_add (hc.const_mul _) ((ha.add hb).const_mul _)]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((hc.const_mul _).add ((ha.add hb).const_mul _)) ?_
  filter_upwards [agreement s w hv hi hf hl X] with p hp
  dsimp only [Pi.add_apply]
  rw [forecast_split s.after hf X p,forecast_split s.before hf X p]
  exact prior_ae (s.after.prior X p) (s.before.prior X p)
    (forecast_continuous _ _ _ _ _ _ hf p Z) hp ht n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative
