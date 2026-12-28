module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Detector.Inspection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Detector.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Detector.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Exchange

/-! The same two sources suffice on all trial geometries. Only a
finite record of annuli is needed, and the two ends use the same
realization filter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion

open Filter MeasureTheory NonGaussian
open Wall (Geometry scale vacuum)
open Delete.Bond (Sample)
open Detection (Mixed Balanced source)
open Detection.Mixing (error)
open Thermal.Ring (radius)
open scoped Topology

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {P Q : ι → Wall.Pair}
    {A d : ℝ} {B K R G : ℕ} {v : Belt Sample B K}

/-- Joint tests at fixed physical radii. Mixing is required only for
a finite list of pairs after the aspect ratio has been chosen. -/
structure Marks (l : Filter ι) (N : ι → ℕ) (P : ι → Wall.Pair) (d A : ℝ) : Prop where
  bounds : SourceBounds l N P d A
  mean : Tendsto (fun i => ∫ σ, (P i).X σ ∂vacuum) l (𝓝 0)
  separate : ∀ t > (0 : ℝ), ∃ I : Type, Nonempty (Wall.Separation.Phase l t N P I)
  exchange : ∀ᶠ i in l, error (P i) ≤ 1/8
  mixing : ∀ R₀ : ℕ, ∃ R G B K : ℕ, R₀ ≤ R ∧ 1 ≤ G ∧ 8 < B ∧ 256 ≤ K ∧
    4 * Detection.width R G 24 ≤ B ∧ ∀ e, ∀ᶠ i in l, Mixed (P i) B K (N i) R G e

namespace Marks

theorem separated (h : Marks l N P d A) (hB : 8 < B) (hK : 256 ≤ K) :
    Separated l B K N P := by
  refine fun e => h.separate _ ?_
  cases e
  · exact Ring.inner_pos hB hK
  · exact zero_lt_one

theorem normalize (h : Marks l N P d A) :
    Tendsto (fun i => ∫ σ, (P i).source σ ∂vacuum) l (𝓝 1) := by
  obtain ⟨_,⟨H⟩⟩ := h.separate 1 one_pos
  exact H.normalize

theorem replace (h : Marks l N P d A)
    (hx : ∀ i, (Q i).X = (P i).X) (hy : ∀ i, (Q i).Y = (P i).Y) :
    Marks l N Q d A := by
  have hs (i) : (Q i).source = (P i).source := by
    funext σ
    rw [Wall.Pair.source, Wall.Pair.source, hx, hy]
  have hl (i) : source (Q i) = source (P i) := by
    rw [source,source,Wall.Pair.original,Wall.Pair.original,hs]
  refine ⟨h.bounds.replace hx hy,?_,?_,?_,?_⟩
  · simpa only [hx] using h.mean
  · intro t ht
    obtain ⟨I,⟨H⟩⟩ := h.separate t ht
    refine ⟨I,⟨⟨H.table,H.plain,H.charged,H.singular,H.first,?_⟩⟩⟩
    intro k a u
    simp_rw [hs]
    exact H.second a u
  · simpa only [error,hs] using h.exchange
  · simpa only [Mixed,hl] using h.mixing

theorem balanced (h : Marks l N P d A) (B K R G : ℕ) (e : Bool) :
    ∀ᶠ i in l, Balanced (P i) B K (N i) R G e := by
  filter_upwards [h.exchange] with i hi side j _
  exact Detection.Inspection.exchange_of_error _ hi j

/-- The crossing probability uses a uniform cost before choosing the
inspection aspect ratio. The constants in the one-wall estimates are
chosen later and can depend on the geometry. -/
theorem choose (h : Marks l N P d A) (ht : Current.BoundedTwist)
    (hd : d ≤ 3) (hn : Tendsto N l atTop) :
    ∃ (B K : ℕ) (Q : ι → Wall.Pair), 8 < B ∧ 256 ≤ K ∧
      Marks l N Q d A ∧ (∀ᶠ i in l, Geometry (Q i) B K (N i)) ∧
      ∀ v : Belt Sample B K, v.spin = Prod.fst →
      (∀ n, v.law n = Delete.law K (radius B K n)) →
      ∀ e, ∀ᶠ i in l, (source (Q i)).real
        (Wall.four Prod.fst ((Delete.observe (Q i) B K (N i)).record e))ᶜ ≤ 1/16 := by
  obtain ⟨R₀,hR₀,hfour⟩ := Detection.four_bound (l := l) ht hd (sq_nonneg A)
  obtain ⟨R,G,B,K,hR,hG,hB,hK,hw,hm⟩ := h.mixing R₀
  obtain ⟨Q,hx,hy,hg⟩ := h.bounds.place hn hB hK
  have h' := h.replace hx hy
  refine ⟨B,K,Q,hB,hK,h',hg,?_⟩
  intro v hs hv e
  obtain ⟨U,hU⟩ := Delete.Source.cover_of_bound ht hn hg (h'.bounds.bound hB hK)
  obtain ⟨_,_,hcut⟩ := Delete.Cover.single_eventual ht U
  have hs' := hcut v hs (fun n b => congrFun (hv n) b) l N Q 1 d hn hg hU
  have hp := h'.bounds.prepared hn hB hK (by omega : 4 ≤ R) hG e
  refine hfour hR hG hw hs (fun n => congrFun (hv n) _) hn hg hs' h'.mean h'.normalize
    hp (h'.balanced B K R G e) ?_
  have he (i) : (Q i).source = (P i).source := by
    funext σ
    rw [Wall.Pair.source,Wall.Pair.source,hx,hy]
  simpa only [Mixed,source,Wall.Pair.original,he] using hm e

end Marks

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion
