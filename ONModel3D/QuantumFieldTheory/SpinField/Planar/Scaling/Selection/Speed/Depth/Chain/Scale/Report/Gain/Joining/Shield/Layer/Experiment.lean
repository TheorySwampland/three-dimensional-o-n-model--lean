module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Spot

/-! The same local probe determines the mark, the first comparison
and the two reference posteriors. The only extra angle information
on the long side is the exterior rim. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset
open Raw (Draw Evidence Probe Weight)
open Frontier.Letter.Physical (daughter extract common feed stopped)
open Experiment (Layout)
open Recovery.Letter (Word)
open scoped Classical

variable {B U : Type} {m : ℕ} {L : Layout m} {b : U → B}
    {x y : Draw L.region (L.State B U)} {i j : L.Index}
    {z : ↥L.nodes}


open Sensor (board parent pins children label cell pixel)
open History (Stage grade Disclosure)

variable {σ : Sensor L} {s : List (Stage (Word B m × U))}
    {T : Type} {t : T}
open Issue (one source)
open StatisticalMechanics

namespace Spot

variable (q : Spot L s.length) (σ : Sensor L) (b : U → B)
    [Fintype B] [Fintype U] [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U]
    (w : Weight L.region (L.State B U))

def probe (σ : Sensor L) (b : U → B) (s : List (Stage (Word B m × U)))
    (q : Spot L s.length) (w : Weight L.region (L.State B U)) :
    Probe L.region (L.State B U) where
  known := q.known σ b s
  rim := angles _ q.rim
  extra := .record (stopped q.middle b)
  read := ((q.known σ b s).join (one σ b s q.home)).reading
  ref := w

theorem fixed (h : q.Fits σ) : (q.probe σ b s w).fixed.Adds
    (total (L.letter B U) q.raw q.tree) :=
  joined (q.support σ b h) ⟨empty_subset _,fun _ _ he =>
    funext fun i => (common (he i.val (q.lower i.property))).symm⟩

theorem wall (h : q.Fits σ) : (q.probe σ b s w).wall.Adds
    (total (L.letter B U) (neighborhood q.raw) q.tree) := by
  refine joined ((q.support σ b h).trans (total_mono ?_ (Subset.refl _)))
    (angles_add sdiff_subset)
  exact subset_neighborhood _

theorem adds : (q.probe σ b s w).fixed.Adds (q.probe σ b s w).full := by
  refine ⟨?_,fun _ _ h => ⟨h.1.1,h.2⟩⟩
  exact union_subset_union subset_union_left (Subset.refl _)

theorem full_code {u v} (h : (q.probe σ b s w).fixed.code u v) :
    (q.probe σ b s w).full.code u v := ⟨⟨h.1,rfl⟩,h.2⟩

theorem inside {j : Site} (hj : j ∉ q.rim) (he : j ∈ (q.probe σ b s w).full.pins) :
    j ∈ (q.probe σ b s w).fixed.pins := by
  rcases mem_union.mp he with he|he
  · exact mem_union_left _ ((mem_union.mp he).resolve_right hj)
  exact mem_union_right _ he

private theorem evidence_eq {W : Type} {D F : Evidence W}
    (hp : D.pins = F.pins) (hc : D.code = F.code) : D = F := by
  cases D
  cases F
  cases hp
  cases hc
  rfl

theorem terminal_eq {p : Pixel L} (ht : q.home = .inl p)
    (hp : ∀ j ∈ q.past, ∃ a, j = .inl a) :
    (q.probe σ b s w).hit = (terminal w (stopped q.mothers b)
      (q.known σ b s).pins q.rim (σ p)).hit := by
  have hk : q.known σ b s = observed (q.known σ b s).pins (stopped q.mothers b) := by
    have he : (q.known σ b s).code =
        (observed (q.known σ b s).pins (stopped q.mothers b)).code := by
      funext u v
      apply propext
      refine ⟨fun h => h.1.symm,fun h => ⟨Eq.symm h,?_⟩⟩
      intro j hj
      obtain ⟨p,rfl⟩ := hp j hj
      rfl
    exact evidence_eq rfl he
  unfold probe terminal
  rw [ht]
  generalize (q.known σ b s).pins = U₀ at hk ⊢
  rw [hk]
  rfl

end Spot

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
