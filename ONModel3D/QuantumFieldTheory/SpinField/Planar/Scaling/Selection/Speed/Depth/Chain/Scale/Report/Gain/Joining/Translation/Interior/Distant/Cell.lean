module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Distant.Run
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Common

/-! The two restricted activations have the same coefficients when the selected support misses the pins. Only the private label changes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Distant

open Finset Filter Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Precision.Seed (Bare Mark)
open Activation.Record (localAtoms wordSlope row unmarkedGraph)
open Shield.Zoom (Columns)
open Translation (Tilt)
open scoped Classical Topology

variable {κ I Z A : Type} {F : Frame κ} {u r B C K B₁ C₁ K₁ : ℝ}
    {X Y M U V : Finset Site} {η b θ : Wide}
    (z : Z)

set_option maxHeartbeats 900000

variable [Fintype I] [DecidableEq I] [Fintype Z]
    {P : Kernels I Z F u r X η θ B C K} {Q : Kernels Empty Z F u r X η θ B₁ C₁ K₁}

open Activation.Record (narrower nest_activation)
variable [Fintype A] [MeasurableSpace A] [Nonempty A]
    (T : Tilt A) (b₀ : Columns A F u r θ)
    (P₀ : Kernels I Z F u r T.zone η θ B C K)
    (Q₀ : Kernels Empty Z F u r T.zone η θ B₁ C₁ K₁)
    (hx : X ⊆ T.zone) (ha : η.val < b.val) (hb : b.val < θ.val)
    (hp : Activation.Record.Scope (record P₀) (shrink P (Subset.rfl : X ⊆ X))
      tracked tracked (nest hx) X)
    (hq : Activation.Record.Scope (record Q₀) (shrink Q (Subset.rfl : X ⊆ X))
      tracked tracked (nest hx) X)

include hp hq in
theorem Idle.row_eq (h : Idle P Q) (hm : Disjoint X M) (t : ℝ) (n : ℕ) :
    row T b₀ z P₀ ha hb (T.zone \ M) t X n =
    N.reindex (fill I z) (measurable_fill z I) (row T b₀ z Q₀ ha hb T.zone t X n) := by
  have h₀ : (T.zone \ M) ∩ X = T.zone ∩ X := by
    apply Subset.antisymm (inter_subset_inter sdiff_subset Subset.rfl)
    intro i hi
    obtain ⟨hv,hi⟩ := mem_inter.mp hi
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨hv,disjoint_left.mp hm hi⟩,hi⟩
  have hP := narrower (shrink_closed P (Subset.rfl : X ⊆ X)) ha hb
  have hQ := narrower (shrink_closed Q (Subset.rfl : X ⊆ X)) ha hb
  have he := (h.scope z).tighten ha hb
  have hh (k : ℕ) : Activation.Record.Equivalent tracked X (fill I z) he.measurable
      (localAtoms b₀ I z X (wordSlope T t) (T.zone \ M) k)
      (localAtoms b₀ Empty z X (wordSlope T t) T.zone k) := by
    intro f _
    rw [fill_atoms z I b₀ h₀,N.eval_reindex]
  have hg := he.project hh hP hQ measurable_tracked measurable_tracked n
  rw [row,row,nest_activation T b₀ I z P₀ ha hb hx _ (hp.tighten ha hb) hP sdiff_subset t n,
    nest_activation T b₀ Empty z Q₀ ha hb hx _ (hq.tighten ha hb) hQ Subset.rfl t n,
    hg,N.reindex_comp,N.reindex_comp]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Distant
end
