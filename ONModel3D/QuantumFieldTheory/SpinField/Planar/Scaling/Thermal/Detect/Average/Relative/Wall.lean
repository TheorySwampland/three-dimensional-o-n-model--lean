module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative.Agreement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Relative.Matched
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Relative.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.Toll
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.History
import Mathlib.Tactic.Positivity

/-! The one-site estimate at any stage of a simultaneous precision
increase, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Bridge.Relative

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Bridge
open Scaling.Equator.Window.Bridge.Relative

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset

open Ramp Ramp.Budget.Trial
open Ramp.Budget.Trial.Magnetic (Sample Tag On fill)
open Stress.Fixed.Construction.Displacement.Report
open StatisticalMechanics.LayerBridge.Exterior (read)

variable {ν : Ramp.Channel.State} {X : ℝ} {U J P Z V : Finset Site} {D : Finset White.Tag}
    {A : Finset Magnetic.Tag} {f : Ramp.Channel.Field → ℝ} {T : ℝ}

open StatisticalMechanics.LayerBridge.Exterior (continuous_read)
open UniqueCFT.Entropy (cmi)
open Magnetic (old labels)

private theorem by_reading (hf : Continuous f) (hl : DependsOn f (V : Set Site))
    (hv : V ⊆ U \ J) (ν : Ramp.Channel.State) (X : ℝ) (D : Finset White.Tag)
    (A : Finset Magnetic.Tag) (p : Magnetic.Sample) :
    forecast β ν X U J D A f p =
      ∫ e, Ramp.Budget.Trial.Magnetic.nextDensity β ν X U J D A p V e * f (fillRegion V p.1.1 e) ∂reference 2 V := by
  let g := fun e => f (fillRegion V p.1.1 e)
  have hg : Continuous g := hf.comp (continuous_fill V p.1.1)
  have he : f = fun σ => g (LayerBridge.Exterior.read V σ) := by
    funext σ
    exact hl fun i hi => by simp [fillRegion,LayerBridge.Exterior.read,show i ∈ V from hi]
  refine Eq.trans ?_ (Ramp.Budget.Trial.Magnetic.integral_reading (β := β) ν X D A p hv hg)
  rw [Ramp.Budget.Trial.Magnetic.reading, integral_map_of_stronglyMeasurable (LayerBridge.Exterior.continuous_read V).measurable
    hg.stronglyMeasurable]
  exact congrArg (fun F => ∫ σ, F σ ∂(Ramp.Budget.Trial.Magnetic.state β ν X U J D A p).toMeasure) he

theorem agreement (s : Ramp.Budget.Trial.Substitute.Frame β ν U P J Z D A) (w : Substitute.Screen U P Z A)
    (hv : V ⊆ U \ (J ∪ Z ∪ P)) (hi : V ⊆ w.V)
    (hf : Continuous f) (hl : DependsOn f (V : Set Site)) (X : ℝ) :
    ∀ᵐ p ∂Magnetic.law ν X A, ∀ᵐ z ∂reference 2 Z,
      forecast β ν X U (J ∪ P ∪ Z) D A f (Magnetic.fill Z (p,z)) =
        forecast β ν X U (J ∪ Z) D A f (Magnetic.fill Z (p,z)) := by
  have hx : V ⊆ U \ (J ∪ P ∪ Z) := by rwa [show J ∪ P ∪ Z = J ∪ Z ∪ P by ac_rfl]
  have hy : V ⊆ U \ (J ∪ Z) :=
    hv.trans (sdiff_subset_sdiff (Subset.refl _) subset_union_left)
  filter_upwards [s.same_density w X hv hi] with p hp
  filter_upwards [hp] with z hz
  rw [by_reading hf hl hx,by_reading hf hl hy,hz]

theorem wall_bound (s : Ramp.Budget.Trial.Substitute.Frame β ν U P J Z D A) (w : Substitute.Screen U P Z A)
    (hv : V ⊆ U \ (J ∪ Z ∪ P)) (hi : V ⊆ w.V)
    (hf : Continuous f) (hl : DependsOn f (V : Set Site))
    (ht : 0 < T) (X : ℝ) (n : ℕ) :
    let μ := Magnetic.law ν X A
    let F := fun L => forecast β ν X U L D A f
    let I := cmi (Magnetic.localH ν X U) (Magnetic.old (truth P)) (Magnetic.labels (White.labels J D) A)
      (Magnetic.old (truth Z))
    (∫ p, (F (J ∪ P) p - F J p)^2 ∂μ) ≤ 4*T * I + 2/T^n *
      ((∫ p, F (J ∪ P ∪ Z) p^(2*(n+1)) ∂μ) + ∫ p, F (J ∪ Z) p^(2*(n+1)) ∂μ) := by
  intro μ F I
  have hu : DependsOn f (U : Set Site) := by
    intro a b h
    exact hl fun i hx => h i (mem_sdiff.mp (hv hx)).1
  obtain ⟨ha,ea⟩ := forecast_average s.after hf hu X (2*(n+1))
  obtain ⟨hb,eb⟩ := forecast_average s.before hf hu X (2*(n+1))
  obtain ⟨hc,ec⟩ := Ramp.Budget.Trial.Magnetic.cmi_divergence s.before.window X s.target s.history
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

end

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset

open Ramp Ramp.Budget.Trial
open Ramp.Budget.Trial.Magnetic (Sample Tag On fill)
open Stress.Fixed.Construction.Displacement.Report
open StatisticalMechanics.LayerBridge.Exterior (read)

variable {ν : Ramp.Channel.State} {X : ℝ} {U J P Z V : Finset Site} {D : Finset White.Tag}
    {A : Finset Magnetic.Tag} {f : Ramp.Channel.Field → ℝ} {T : ℝ}

open StatisticalMechanics.PhaseDiagram
open NonGaussian (boxSum)
open NonGaussian.Bridge.Prediction (coord coord_cont)
open NonGaussian.Threshold (boxSum_pos)
open UniqueCFT.Entropy (cmi)
open Magnetic (old labels)
open LayerBridge.Surface (InRegion)

variable {Λ : Finset Site} {R k n : ℕ} {Z₀ N J₀ ε K : ℝ}

theorem one_point (hν : Row β ν) (hk : (k:ℝ) ≤ ε*n)
    (hK : 0 < K) (hm : Pointwise β ν (n+1) K)
    (σ : SpinConfiguration 2) (x : Site) (i : Fin 2)
    (hmass : (R:ℝ) * Thermal.m β ≤ 1)
    (hμ : LayerBridge.Surface.InRegion β U (volumeLaw β Λ 0 σ)) (hu : U ⊆ Λ)
    (hj : J ⊆ U) (hp : P ⊆ U) (hd : ∀ j ∈ D, j.1 ∈ U)
    (ha : ∀ j ∈ A, j.2.1 ⊆ U) (hx : 0 < X)
    (hN : 1 ≤ N) (hJ : 0 ≤ J₀) (hz : Z₀/X ≤ 1 / NonGaussian.boxSum ν R) (hv : Limited D (Z₀+Z₀))
    (hc : move x (box (R+1)) ⊆ U)
    (hs : Disjoint (P ∪ J) (move x (box (R+1))))
    (ht : ∀ j ∈ A, Disjoint j.2.1 (move x (box R))) :
    let μ := volumeLaw β Λ 0 σ
    let Q := move x (box (R+1)) \ move x (box R)
    cmi (Magnetic.localH μ X U) (Magnetic.old (truth P)) (Magnetic.labels (White.labels J D) A)
      (Magnetic.old (truth Q)) ≤ J₀ →
    let F := fun L => forecast β μ X U L D A (NonGaussian.Bridge.Prediction.coord i x)
    (∫ p, (F (J ∪ P) p - F J p)^2 ∂Magnetic.law μ X A) ≤
      4*(1+K) * (NonGaussian.boxSum ν R / ((R:ℝ)+1)^3) * (N^ε * J₀ + 1/N^k) := by
  intro μ Q hq F
  let V := move x (box R)
  have hV : V ⊆ move x (box (R+1)) :=
    map_subset_map.mpr (Pressure.box_succ _)
  have hc' := hV.trans hc
  have h₁ : Disjoint (J ∪ P) (move x (box (R+1))) := by rwa [union_comm]
  have h₂ : Disjoint J (move x (box (R+1))) := h₁.mono_left subset_union_left
  have hQ : Q ⊆ U \ (J ∪ P) := fun z hz =>
    mem_sdiff.mpr ⟨hc (mem_sdiff.mp hz).1,disjoint_right.mp h₁ (mem_sdiff.mp hz).1⟩
  have hQ' : Q ⊆ U \ J :=
    hQ.trans (sdiff_subset_sdiff (Subset.refl _) subset_union_left)
  have hD : V ⊆ U \ (J ∪ Q ∪ P) := by
    intro z h
    refine mem_sdiff.mpr ⟨hc' h,?_⟩
    rw [show J ∪ Q ∪ P = J ∪ P ∪ Q by ac_rfl]
    exact fun hh => (mem_union.mp hh).elim (disjoint_right.mp h₁ (hV h))
      (fun hh => (mem_sdiff.mp hh).2 h)
  have hr := (hμ U (Subset.refl _)).window
  have s : Ramp.Budget.Trial.Substitute.Frame β μ U P J Q D A :=
    ⟨hμ,hp,⟨hr,hj,hQ',hd,ha⟩,⟨hr,union_subset hj hp,hQ,hd,ha⟩⟩
  let w : Substitute.Screen U P Q A := {
    V := V
    cover := hc'
    wall := hQ.trans sdiff_subset
    boundary := by
      intro z hz
      by_cases h : z ∈ V
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_sdiff.mpr ⟨neighbor_ball x R hz,h⟩)
    outside := (hs.mono_left subset_union_left).mono_right hV
    split := fun j h => .inr fun _ hh =>
      mem_sdiff.mpr ⟨ha j h hh,disjoint_left.mp (ht j h) hh⟩ }
  have hl : DependsOn (NonGaussian.Bridge.Prediction.coord i x) (V : Set Site) := by
    intro a b h
    exact congrArg (fun y : Spin 2 => y.val i) (h x (in_cube.mpr (by rw [dist_self]; positivity)))
  have h₃ : Disjoint Q V := sdiff_disjoint
  have h₄ := disjoint_union_left.mpr ⟨h₁.mono_right hV,h₃⟩
  have h₅ := disjoint_union_left.mpr ⟨h₂.mono_right hV,h₃⟩
  have hg : 0 < NonGaussian.boxSum ν R / ((R:ℝ)+1)^3 := div_pos (hν.boxSum_pos R) (by positivity)
  refine (wall_bound s w hD (Subset.refl V) (NonGaussian.Bridge.Prediction.coord_cont i x) hl
    (mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hN) ε) hg) X n).trans ?_
  exact cutoff hN hJ hg hK hk hq
    (hm σ x i hmass hr hu s.after.enlarged hd ha hx hz hv hc h₄ ht)
    (hm σ x i hmass hr hu s.before.enlarged hd ha hx hz hv hc h₅ ht)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Bridge.Relative
end
