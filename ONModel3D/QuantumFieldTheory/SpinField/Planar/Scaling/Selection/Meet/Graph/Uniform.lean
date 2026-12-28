module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph.Cut

/-! Uniformity over varying graph and template positions at the selected
cutoff. The slot index may depend on all the previous choices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph

open WordJet Filter Finset

open Real

variable {ι E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    {l : Filter ι} {y : ι → E} {a : ι → ℝ} {Z : ι → T}
    {p : ι → FormalMultilinearSeries ℝ E T} {U : ι → T →L[ℝ] T}
    {S : ι → Assembly T} {L H c : ℝ} {D : ℕ}

/-- The filter of all visits with a chosen graph summand, template
position and factor. Pulling the visit filter back to this space is
essential to obtain a common threshold. -/
structure Place (S : ι → Assembly T) where
  time : ι
  piece : (S time).Ω
  slot : {i // i ∈ ((S time).piece piece).slots}

def Place.value (v : Place S) : Slot := ((S v.time).piece v.piece).factor v.slot.val

theorem positive (ha : PositiveScale l a) (S : ι → Assembly T) :
    PositiveScale (comap (Place.time (S := S)) l) (fun v => a v.time) :=
  ⟨tendsto_comap.eventually ha.pos, ha.zero.comp tendsto_comap⟩

/-- Only per-slot bounds are supplied. The opening of the cuts, including
its signed weights, is the same for the three evaluations. -/
structure Opened (l : Filter ι) (y : ι → E) (a : ι → ℝ) (Z : ι → T)
    (U : ι → T →L[ℝ] T) (p : ι → FormalMultilinearSeries ℝ E T)
    (S : ι → Assembly T) (L H c : ℝ) (D : ℕ) : Prop where
  homogeneous : ∀ i, ∀ᶠ s in l, term p i y s = (S s).collect ((S s).coefficient i)
  target : ∀ᶠ s in l, U s (Z s) = (S s).target
  cost : ∀ᶠ s in l, (S s).Bounded (exp (L * window a s))
  slots : Transfer (comap (Place.time (S := S)) l) (fun v => a v.time) Place.value H c D

theorem Opened.cut (h : Opened l y a Z U p S L H c D) :
    Cut l y a Z U p S L H c D where
  homogeneous := h.homogeneous
  target := h.target
  cost := h.cost
  last := by
    filter_upwards [eventually_comap.mp h.slots.stationary] with s hs
    exact fun x i hi => hs ⟨s,x,i,hi⟩ rfl
  moving R := by
    filter_upwards [h.slots.control.accuracy R] with m hm
    filter_upwards [eventually_comap.mp hm, eventually_comap.mp (h.slots.control.bounded m)]
      with s hs hu
    exact fun x i hi => ⟨hu ⟨s,x,i,hi⟩ rfl, hs ⟨s,x,i,hi⟩ rfl⟩

/-- This cut calculation is sufficient for the comparison of the full
weighted table at common depth. -/
theorem of_slots {cut : ℕ → ι → T →L[ℝ] T}
    {layer : ℕ → ℕ → ι → FormalMultilinearSeries ℝ E T} (ha : PositiveScale l a)
    (h : ∀ B, ∃ L H c : ℝ, 0 ≤ H ∧ 0 < c ∧ ∀ᶠ D in atTop, ∃ S,
      Opened l y a Z (cut B) (layer B D) S L H c D) :
    Prediction l y a Z cut layer := by
  apply prediction ha
  intro B
  obtain ⟨L, H, c, hH, hc, hd⟩ := h B
  refine ⟨L, H, c, hH, hc, ?_⟩
  filter_upwards [hd] with D hD
  obtain ⟨S, hs⟩ := hD
  exact ⟨S, hs.cut⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph
