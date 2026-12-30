module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Density
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Known
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Submodular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.Toll
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.Exclusion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Fisher.Estimate

/-! The exact outer wall screens the conditional angular density of a
smaller true record, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Substitute

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Trial Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset

open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Sample Tag On fill)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {ν : Channel.State} {J W P Z U L : Finset Site} {D : Finset White.Tag}
    {A : Finset Magnetic.Tag} {X : ℝ}

open UniqueCFT.Entropy

private theorem measurable_divergence (h : History β ν U L Z D A)
    (h' : History β ν U (L ∪ P) Z D A) (X : ℝ) :
    Measurable (fun p => divergence (reference 2 Z) (h'.prior X p).d (h.prior X p).d) := by
  let F := fun r : Magnetic.Sample × Pattern 2 Z =>
    delta ((h'.prior X r.1).d r.2) ((h.prior X r.1).d r.2)
  have hf : Measurable F := by
    have hu := h'.prior_measurable X
    have hv := h.prior_measurable X
    exact ((hu.mul (hu.log.sub hv.log)).sub hu).add hv
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

private theorem divergence_on (h : History β ν U L Z D A)
    (h' : History β ν U (L ∪ P) Z D A) (X : ℝ) :
    Magnetic.On (L ∪ P) D A (fun p => divergence (reference 2 Z) (h'.prior X p).d (h.prior X p).d) := by
  intro p q hs hn hm
  exact congrArg₂ (divergence (reference 2 Z))
    (funext fun z => h'.prior_on X z p q hs hn hm)
    (funext fun z => h.prior_on X z p q (fun i hi => hs i (mem_union_left _ hi)) hn hm)

namespace Frame
open Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Frame

variable (s : Frame β ν U P L Z D A) (w : Screen U P Z A) {Q : Finset Site}

include s

/-- After the outer wall has been revealed, the conditional density
of the inner true angles is independent of the terminal. This holds
simultaneously in every output angle for almost every wall. -/
theorem same_density (X : ℝ) (hq : Q ⊆ U \ (L ∪ Z ∪ P)) (hi : Q ⊆ w.V) :
    ∀ᵐ p ∂Magnetic.law ν X A, ∀ᵐ z ∂reference 2 Z,
      Magnetic.nextDensity β ν X U (L ∪ P ∪ Z) D A (Magnetic.fill Z (p,z)) Q =
        Magnetic.nextDensity β ν X U (L ∪ Z) D A (Magnetic.fill Z (p,z)) Q := by
  have r : History β ν U (L ∪ Z) Q D A :=
    ⟨s.before.window, s.before.enlarged,
      hq.trans (sdiff_subset_sdiff (Subset.refl _) subset_union_left),
      s.before.white, s.before.trial⟩
  have r' : History β ν U (L ∪ Z ∪ P) Q D A :=
    ⟨s.before.window, union_subset s.before.enlarged s.target, hq,
      s.before.white, s.before.trial⟩
  let f := fun p => divergence (reference 2 Q) (r'.prior X p).d (r.prior X p).d
  obtain ⟨i,h⟩ := Magnetic.cmi_divergence s.before.window X s.target s.before.enlarged
    s.before.white s.before.trial hq
  rw [(Screen.zero w) s.region X s.history s.target s.before.white (Magnetic.inside_truth.mpr hi)] at h
  have hn : 0 ≤ f := fun p => divergence_nonneg (r'.prior X p).pos (r.prior X p).pos
  have hz : ∀ᵐ p ∂Magnetic.law ν X A, f p = 0 :=
    (integral_eq_zero_iff_of_nonneg hn i).mp h.symm
  have he : L ∪ P ∪ Z = L ∪ Z ∪ P := by ac_rfl
  have ho : Magnetic.On (L ∪ P ∪ Z) D A f := he.symm ▸ divergence_on r r' X
  filter_upwards [s.after.fiber (measurable_divergence r r' X) ho hz] with p hp
  rw [he]
  filter_upwards [hp] with z hzero
  exact divergence_zero (Magnetic.nextDensity_continuous ..) (Magnetic.nextDensity_continuous ..)
    (fun _ => Magnetic.nextDensity_pos ..) (fun _ => Magnetic.nextDensity_pos ..) hzero

end Frame

end

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset UniqueCFT.Entropy
open NonGaussian (boxSum)
open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Entry old localH)

variable {ν : Channel.State} {U Λ S : Finset Site} {D : Finset White.Tag}
    {F G : Finset Magnetic.Entry} {X M E C γ Z : ℝ} {R : ℕ}

theorem Generated.known (h : Generated S D F)
    (hν : ResamplesWindow β U ν) (X : ℝ) (P : Finset Magnetic.Entry) :
    cmi (Magnetic.localH ν X U) P (Magnetic.old (White.labels S D)) (Magnetic.fresh F.toRight) = 0 := by
  apply Magnetic.private_channels hν
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  intro x hx
  exact mem_toLeft.mpr (mem_toLeft.mpr (Magnetic.mem_old.mpr
    (mem_union_left _ ((mem_truth _ _).mpr (h.2.2 j hj hx)))))

/-- A restored panel is bounded by its information against true pins,
whole old magnetic windows, and the old white readings. The conditional
information first drops the conditioning by the chain rule. -/
theorem lift (hν : ResamplesWindow β U ν) (X : ℝ) {Y : Panel}
    (h : Generated S D (F ∪ G)) (he : Disjoint D (Bridge.tags Y))
    (hs : S ⊆ U) (hd : ∀ j ∈ D, j.1 ∈ U) (hy : Y.support ⊆ U) :
    cmi (Magnetic.localH ν X U) F G (Magnetic.old Y.read) ≤ cmi (White.H ν X) (White.labels S D) ∅ Y.read := by
  let L := Magnetic.old (White.labels S D)
  let A := Magnetic.fresh (F ∪ G).toRight
  have hw : Disjoint (Magnetic.old Y.read) (L ∪ A) :=
    disjoint_union_right.mpr ⟨Magnetic.old_disjoint (disjoint S he).symm, Magnetic.old_fresh ..⟩
  have ht : Disjoint (Magnetic.old Y.read) G := hw.mono_right (subset_union_right.trans h.cover)
  have hb : Magnetic.Inside U L := by
    apply Magnetic.inside_old.mpr
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    rcases mem_union.mp hj with ht' | hw'
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp ht'
      exact hs hi
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw'
    exact hd i hi
  have hc : Magnetic.Inside U (Magnetic.old Y.read) := Magnetic.inside_old.mpr (by rwa [sites_read])
  have hssa := Magnetic.submodular hν X
  rw [cmi_symm]
  have h₁ : cmi (Magnetic.localH ν X U) (Magnetic.old Y.read) G F ≤
      cmi (Magnetic.localH ν X U) (Magnetic.old Y.read) ∅ (G ∪ F) := by
    rw [cmi_chain, empty_union]
    exact le_add_of_nonneg_left (hssa.cmi_nonneg_of_disjoint ht)
  apply h₁.trans
  rw [union_comm G F]
  apply (hssa.cmi_mono (Subset.refl _) h.cover hw).trans
  rw [cmi_chain, empty_union, (Generated.known h) hν X, add_zero, cmi_symm,
    Magnetic.local_cmi ν X hb (by simp [Magnetic.Inside]) hc]
  have h₀ : Magnetic.H ν X ∅ = White.H ν X ∅ := by
    simpa only [Magnetic.old, image_empty] using Magnetic.H_old ν X ∅
  simp only [L, cmi, empty_union, union_empty, ← Magnetic.old_union, Magnetic.H_old, h₀, le_refl]

end

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset UniqueCFT.Entropy
open NonGaussian (boxSum)
open Critical
open Magnetic (Entry old localH)
open Shell.Fisher (factor)

variable {ν : Channel.State} {U Λ S : Finset Site} {D : Finset White.Tag}
    {F G : Finset Magnetic.Entry} {X M E C γ Z : ℝ} {R : ℕ}

/-- The same estimate for a resampled region of an ambient free volume. -/
theorem finite (a : Bridge.Calibration β ν E C γ) (σ : SpinConfiguration 2)
    (hν : ResamplesWindow β U (volumeLaw β Λ 0 σ)) (Y : Panel)
    (hu : U ⊆ Λ) (hx : 0 < X) (hz : 0 ≤ Z) (hm : 0 ≤ M) (hp : Z / X ≤ M / NonGaussian.boxSum ν R)
    (hmass : (R:ℝ) * Thermal.m β ≤ 1) (hd : ∀ j ∈ D, j.1 ∈ U) (hw : Y.Fits U Z) (hv : Bridge.Limited D Z)
    (he : Disjoint D (Bridge.tags Y)) (hs : S ⊆ U)
    (h : Generated S D (F ∪ G))
    (hc : ∀ x ∈ Y.support, move x (box (R+1)) ⊆ Λ)
    (ht : ∀ x ∈ Y.support, Disjoint S (move x (box R))) :
    cmi (Magnetic.localH (volumeLaw β Λ 0 σ) X U) F G (Magnetic.old Y.read) ≤
      Y.support.card * (Z / X) * (Shell.Fisher.factor E C γ * (1+M) *
        (NonGaussian.boxSum ν R / ((R:ℝ)+1)^3)) := by
  apply (lift hν X h he hs hd hw.1).trans
  have : Coupling β := ⟨a.free.pos,a.free.le⟩
  exact Shell.Fisher.finite a σ Y hx hz hm hp hmass (fun j hj => hu (hd j hj))
    ⟨hw.1.trans hu, hw.2⟩ hv he (hs.trans hu) (union_empty _) hc ht

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Substitute
end
