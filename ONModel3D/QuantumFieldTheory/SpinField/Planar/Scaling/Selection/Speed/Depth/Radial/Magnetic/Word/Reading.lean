module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Reading

/-! Read the corrected table and the original response on the same lattice
visits. The correction only needs a comparison at the adjacent displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word

open Filter Asymptotics Module Meet Selection.Path Selection.Path.Series
open MeasureTheory Move Secant
open Residue (ReferenceData Observations)
open scoped Topology

variable {X : Type} {V G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {p : Family ℕ X V} {u : Family ℕ X X} {R : Family ℕ X (X →L[ℝ] G)}
    {c : Family ℕ X (G →L[ℝ] V)} {d : ℕ → X}

theorem origin_adjust (p : Family ℕ X V) (c : Family ℕ X (G →L[ℝ] V))
    (R : Family ℕ X (X →L[ℝ] G)) (u : Family ℕ X X) (n : ℕ) :
    origin (adjust p (c ⋄ R) u n) =
      origin (p n) + origin (c n) (origin (R n) (origin (u n))) := by
  rw [adjust,Pi.add_apply,origin,FormalMultilinearSeries.add_apply,_root_.add_apply,
    Series.apply,Series.diag,Finset.sum_range_one]
  change origin (p n) + origin ((c ⋄ R) n) (origin (u n)) = _
  rw [Layer.origin_chain]
  rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ X]
    {E U H Λ : Type*} {T : ℝ → Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U] [NormedAddCommGroup H]
    [∀ η, NormedAddCommGroup (T η)] [∀ η, NormedSpace ℝ (T η)]
    {S : ReferenceData X E V U T} {b : Basis ι ℝ X} {F : ι → MvPowerSeries ι ℂ}
    {h : X → H} {l : Filter ℕ} {w : ℕ → ℝ} {r : Λ → X} {s : Λ → Λ}
    {Ω D Y : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {A : V → G →L[ℝ] U} {C : V → G →L[ℝ] V}
    {e : Chart.Equation (S.Z 0) G D Y}
    {I : Insertion μ (S.Z 0) S.L e.period A C}
    {t : FormalMultilinearSeries ℝ V (G →L[ℝ] U)}
    {z : ℕ → V} {ρ : ℕ → X →L[ℝ] G}

/-- The signed correction is applied once. The insertion package here has
the same full field as the bulk and contact calculation near the base. -/
theorem reading_of_correction
    (ht : HasFPowerSeriesAt A t (S.Z 0)) (hI : I.full =ᶠ[𝓝 (S.Z 0)] A)
    (hw : PositiveScale l w) (hd : d =O[l] w)
    (hu : BoundedCoeff l u) (h₀ : ∀ n, origin (u n) = d n)
    (ho : Tendsto (fun n => origin (p n)) l (𝓝 (S.Z 0)))
    (hp : Observations l b F w h S.Z r s p u)
    (hs : Adjacent l w d p) (hs' : Adjacent l w d u)
    (hR : BoundedCoeff l R) (hR' : BoundedCoeff l (fun n => R (n+1)))
    (hr : Translates l w d R (fun n => R (n+1))) (hi : Nondegenerate l R)
    (hc : BoundedCoeff l c) (hc' : Adjacent l w d c)
    (he : ∀ᶠ n in l, ∀ j, j = n ∨ j = n+1 →
      origin (p j) + origin (c j) (origin (R j) (d j)) = z j ∧ origin (R j) = ρ j)
    (hper : e.Sample l w p u R)
    (hins : Modulo l w u (derivative (Move.read S.L p) +
      (fixed X S.L ⋄ (c ⋄ R)) ⋄ derivative u) (atTable t (S.Z 0) p ⋄ R)) :
    Nonempty (Reading (S := S) e I b F h r s l w z ρ d) := by
  have hB := chain_bounded hc hR
  have hB' := hc'.chain (Adjacent.of_translates hr) hc hR hw.zero hd
  have hdu : (fun n => origin (u n)) =O[l] w := by rwa [show _ = d from funext h₀]
  have ht' := ht.congr hI.symm
  obtain ⟨sample⟩ := corrected_sample hw hp.bounded ho hu hdu hB hper
  obtain ⟨K,hK,hK'⟩ := corrected_insertion S.L hw hp.bounded ho hu hdu hR hB ht'.analyticAt
    (Evaluates.field ht' hp.bounded ho hw.zero) hins
  refine ⟨⟨adjust p (c ⋄ R) u,u,R,⟨corrected_observations hw hu hB hp,
    hs.adjust hB' hs' hB hu hw.zero hd,hs'⟩,hu,h₀,?_,hd,hi,⟨hR,hR',hr⟩,sample,K,hK,hK'⟩⟩
  filter_upwards [he] with n hn
  rw [origin_adjust,origin_adjust,h₀,h₀]
  exact ⟨hn _ (.inl rfl),hn _ (.inr rfl)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word
end
