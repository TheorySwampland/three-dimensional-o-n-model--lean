module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative.White
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative.Definition

/-! Transfer the projection identity from a finite channel to the
actual joint law of spins and all white reports, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Bridge.Relative

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Bridge
open Scaling.Equator.Window.Bridge.Relative

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Capacity
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (observedSites coord coord_cont)


open Ramp.White (Sample On Tag)

variable {Λ : Finset Site} {K : Type} [Fintype K]
    {A : Channel ↥Λ K} {X : ℝ} {D : Finset Ramp.White.Tag}
    (l : Layout A X D) (σ : SpinConfiguration 2) (S : Finset Site) (i : Fin 2) (x : ↥Λ)
local notation "G" => NonGaussian.Bridge.freeGraph (le_of_lt (coupling_pos β)) Λ
local notation "T" => NonGaussian.Bridge.Prediction.observedSites Λ S
local notation "μ" => Ramp.White.law (volumeLaw β Λ 0 σ) X

variable (β) in
variable [Coupling β] in
def projected (p : Ramp.White.Sample) := A.value G T (NonGaussian.Bridge.Prediction.coord i x) (l.project p)

variable [Coupling β] in
theorem projected_measurable : Measurable (projected β l S i x) :=
  (A.forecast_cont G T (NonGaussian.Bridge.Prediction.coord_cont i x)).measurable.comp l.project_meas

variable [Coupling β] in
theorem projected_bound (p : Ramp.White.Sample) : |projected β l S i x p| ≤ 1 :=
  A.forecast_bound G T _ _ (Channel.coord_bound i x)

variable [Coupling β] in
theorem value_pins (A : Channel ↥Λ K) : UsesPins T (A.value G T (NonGaussian.Bridge.Prediction.coord i x)) :=
  fun ξ η y => (A.forecast_splice G T ξ y (NonGaussian.Bridge.Prediction.coord i x) η).symm

variable [Coupling β] in
theorem projected_estimate (k : ℕ) :
    (∫ p, projected β l S i x p ^ k ∂μ) = A.estimate G T (NonGaussian.Bridge.Prediction.coord i x) k :=
  l.integral_project σ (coupling_pos β).le (F := fun p => A.value G T (NonGaussian.Bridge.Prediction.coord i x) p ^ k)
    ((A.forecast_cont G T (NonGaussian.Bridge.Prediction.coord_cont i x)).pow k).measurable
    (fun ξ η y => congrArg (· ^ k) (value_pins (β := β) S i x A ξ η y))

variable [Coupling β] in
theorem projected_test (hs : S ⊆ Λ) {m : Ramp.White.Sample → ℝ} (ho : Ramp.White.On S D m)
    (hm : Measurable m) (hc : ∀ y, Continuous fun ξ => m (ξ,y)) {M : ℝ} (hb : ∀ p, |m p| ≤ M) :
    (∫ p, m p * NonGaussian.Bridge.Prediction.coord i x.val p.1 ∂μ) =
      ∫ p, m p * projected β l S i x p ∂μ := by
  let u := m ∘ l.write
  have hu := l.pull_pins hs ho
  have hv : Measurable u := hm.comp l.write_meas
  have hh : ∀ y, Continuous fun ξ => u (ξ,y) :=
    fun y => (hc (l.write (fun _ => XY.aligned 0,y)).2).comp (continuous_fill Λ XY.aligned)
  have he : m = fun p => u (l.project p) := funext fun p => (l.write_project hs ho p).symm
  let F := fun p : Channel.Data ↥Λ K => u p * NonGaussian.Bridge.Prediction.coord i x p.1
  let H := fun p : Channel.Data ↥Λ K => u p * A.value G T (NonGaussian.Bridge.Prediction.coord i x) p
  have hf : UsesPins (NonGaussian.Bridge.Prediction.observedSites Λ Λ) F := by
    intro ξ η y
    rw [show splice (NonGaussian.Bridge.Prediction.observedSites Λ Λ) η ξ = ξ by funext j; simp [splice,j.property]]
  have hh' : UsesPins T H := fun ξ η y => congrArg₂ (· * ·) (hu ξ η y) (value_pins (β := β) S i x A ξ η y)
  have hF : Measurable F := hv.mul ((NonGaussian.Bridge.Prediction.coord_cont i x).measurable.comp measurable_fst)
  have hH : Measurable H := hv.mul (A.forecast_cont G T (NonGaussian.Bridge.Prediction.coord_cont i x)).measurable
  rw [he]
  refine (l.integral_project σ (coupling_pos β).le hF hf).trans
    (Eq.trans ?_ (l.integral_project σ (coupling_pos β).le hH hh').symm)
  rw [show NonGaussian.Bridge.Prediction.observedSites Λ Λ = Finset.univ by ext j; simp [j.property]]
  exact replace_value A G T hu hv (fun p => hb _) hh (NonGaussian.Bridge.Prediction.coord_cont i x) (Channel.coord_bound i x)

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
open NonGaussian.Bridge.Prediction (coord coord_cont)

variable {Λ S : Finset Site} {K : Type} [Fintype K] {B : Bridge.Channel ↥Λ K}
    (l : Layout B X D) (σ : SpinConfiguration 2) (i : Fin 2) (x : ↥Λ)

local notation "μ" => volumeLaw β Λ 0 σ

variable [Coupling β] in
theorem signed_test (hs : S ⊆ Λ) (ha : ∀ j ∈ A, j.2.1 ⊆ S)
    {m : Magnetic.Sample → ℝ} (hm : Measurable m) (hb : ∀ p, |m p| ≤ 1)
    (hc : ∀ y b, Continuous fun ξ => m ((ξ,y),b))
    (ho : Magnetic.On S D A m) :
    (∫ p, m p * NonGaussian.Bridge.Prediction.coord i x.val p.1.1 ∂Magnetic.law μ X A) =
      ∫ p, m p * projected β l S i x p.1 ∂Magnetic.law μ X A := by
  have hf : Measurable (fun p : Magnetic.Sample => m p * NonGaussian.Bridge.Prediction.coord i x.val p.1.1) :=
    hm.mul ((NonGaussian.Bridge.Prediction.coord_cont i x.val).measurable.comp measurable_fst.fst)
  have hg : Measurable (fun p : Magnetic.Sample => m p * projected β l S i x p.1) :=
    hm.mul ((projected_measurable (β := β) l S i x).comp measurable_fst)
  rw [sign_integral μ X A hf (fun p => by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Bridge.Channel.coord_bound ..)).trans (hb _)),
    sign_integral μ X A hg (fun p => by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (projected_bound ..)).trans (hb _))]
  refine integral_congr_ae (ae_of_all _ fun b => ?_)
  let u := fun w : White.Sample => Magnetic.factor A (w,b) * m (w,b)
  have hu : White.On S D u := by
    intro p q h₁ h₂
    exact congrArg₂ (· * ·) (Magnetic.factor_on ha h₁ (fun _ _ => rfl))
      (ho _ _ h₁ h₂ (fun _ _ => rfl))
  have hv : Measurable u :=
    ((Magnetic.measurable_factor A).mul hm).comp measurable_prodMk_right
  have hw (y) : Continuous fun ξ => u (ξ,y) :=
    (Magnetic.continuous_factor A ((XY.aligned,y),b)).mul (hc y b)
  have hB (w) : |u w| ≤ (3/2:ℝ)^A.card := by
    unfold u
    rw [abs_mul,abs_of_pos (Magnetic.factor_pos _ _)]
    exact (mul_le_of_le_one_right (Magnetic.factor_pos _ _).le (hb _)).trans
      (Magnetic.factor_bounds ..).2
  simp only [← mul_assoc]
  exact projected_test l σ S i x hs hu hv hw hB

end

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (boxSum)
open Ramp Ramp.Budget.Trial
open Magnetic (old labels)
open UniqueCFT.Entropy (cmi)

variable (β) in
def Bound (ν : Ramp.Channel.State) (ε : ℝ) (k : ℕ) (F : ℝ) : Prop :=
  ∀ {R : ℕ} {Λ U P J : Finset Site} {D : Finset White.Tag} {A : Finset Magnetic.Tag}
    {X Z N J₀ : ℝ} (σ : SpinConfiguration 2) (Y : Panel),
    let μ := volumeLaw β Λ 0 σ
    (R:ℝ) * Thermal.m β ≤ 1 →
    LayerBridge.Surface.InRegion β U μ → U ⊆ Λ → J ⊆ U → P ⊆ U →
    (∀ j ∈ D, j.1 ∈ U) → (∀ j ∈ A, j.2.1 ⊆ U) →
    0 < X → 0 ≤ Z → 1 ≤ N → 0 ≤ J₀ → Z/X ≤ 1 / NonGaussian.boxSum ν R →
    Y.Fits U Z → Limited D Z → (∀ j ∈ D, j.1 ∉ Y.support) →
    (∀ x ∈ Y.support, move x (box (R+1)) ⊆ U) →
    (∀ x ∈ Y.support, Disjoint (P ∪ J) (move x (box (R+1)))) →
    (∀ x ∈ Y.support, ∀ j ∈ A, Disjoint j.2.1 (move x (box R))) →
    (∀ v ∈ Set.Icc (0:ℝ) 1, ∀ x ∈ Y.support,
      cmi (Magnetic.localH μ X U) (Magnetic.old (truth P))
        (Magnetic.labels (White.labels J (D ∪ (Panel.mk Y.support (fun z => v * Y.weight z)).read.toRight)) A)
        (Magnetic.old (truth (move x (box (R+1)) \ move x (box R)))) ≤ J₀) →
    cmi (Magnetic.localH μ X U) (Magnetic.old (truth P)) (Magnetic.labels (White.labels J D) A) (Magnetic.old Y.read) ≤
      (Y.support.card * (Z/X) * (F * (NonGaussian.boxSum ν R / ((R:ℝ)+1)^3))) * (N^ε * J₀ + 1/N^k)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Bridge.Relative
end
