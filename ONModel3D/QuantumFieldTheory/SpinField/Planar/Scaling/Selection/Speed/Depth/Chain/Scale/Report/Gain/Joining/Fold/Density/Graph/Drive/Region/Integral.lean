module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Drive.Region.Domain
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Reassemble all complete shells up to the selected depths. The identity is exact for an arbitrary integrable observable, and therefore holds coefficient by coefficient for the true lattice reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Drive.Region

open Filter MeasureTheory Network Network.Flow
open Network.Flow.Joint.Density
open QFTInfra.Foundation (Point radius)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {N : Tuning κ}
    {g : Sphere} {w : Flow.Family} {p : Hulled} {q : Rooted}
    {i j n K T : ℕ} {x y : Point 2}

set_option maxHeartbeats 1400000
set_option maxRecDepth 4200

variable {a b c : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point 2 → E} {μ : Measure (Point 2)}

theorem ring_split (z : Point 2) (ha : a ≤ b) (hb : b ≤ c) :
    ring z a c = ring z a b ∪ ring z b c := by
  ext y
  constructor
  · rintro ⟨hx,hy⟩
    rcases lt_or_ge (radius (y-z)) b with h | h
    · exact Or.inl ⟨hx,h⟩
    exact Or.inr ⟨h,hy⟩
  rintro (h | h)
  · exact ⟨h.1,h.2.trans_le hb⟩
  exact ⟨ha.trans h.1,h.2⟩

theorem ring_empty (z : Point 2) (a : ℝ) : ring z a a = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ h => h.2.not_ge h.1

theorem integral_add (ha : a ≤ b) (hb : b ≤ c) (h : IntegrableOn f (ring x a c) μ) :
    (∫ y in ring x a c, f y ∂μ) =
      (∫ y in ring x a b, f y ∂μ) + ∫ y in ring x b c, f y ∂μ := by
  rw [ring_split x ha hb] at h ⊢
  exact setIntegral_union (Set.disjoint_left.mpr fun _ h₁ h₂ => h₁.2.not_ge h₂.1)
    (measurable_ring ..) (h.mono_set Set.subset_union_left) (h.mono_set Set.subset_union_right)

theorem integral_close (h : IntegrableOn f (collar F N q K) μ) :
    (∫ y in collar F N q K, f y ∂μ) =
      ∑ n ∈ Finset.range K, ∫ y in Annulus.close F N q n, f y ∂μ := by
  induction K with
  | zero => rw [collar,inner_zero,ring_empty,MeasureTheory.setIntegral_empty,Finset.sum_range_zero]
  | succ K ih =>
    have ha := inner_anti F N q.2.1 (Nat.le_succ K)
    have hb := (inner_anti F N q.2.1 (Nat.zero_le K)).trans_eq (inner_zero ..)
    have hi : IntegrableOn f (collar F N q K) μ :=
      h.mono_set fun _ hz => ⟨ha.trans hz.1,hz.2⟩
    rw [Finset.sum_range_succ,← ih hi]
    exact (integral_add ha hb h).trans (add_comm ..)

theorem integral_remote (h : IntegrableOn f (far F N p.2 T) μ) :
    (∫ y in far F N p.2 T, f y ∂μ) =
      ∑ n ∈ Finset.range T, ∫ y in Annulus.remote F N p n, f y ∂μ := by
  induction T with
  | zero => rw [far,ring_empty,MeasureTheory.setIntegral_empty,Finset.sum_range_zero]
  | succ T ih =>
    have ha := outer_mono F N p.2 (Nat.zero_le T)
    have hb := outer_mono F N p.2 (Nat.le_succ T)
    have hi : IntegrableOn f (far F N p.2 T) μ :=
      h.mono_set fun _ hz => ⟨hz.1,hz.2.trans_le hb⟩
    rw [Finset.sum_range_succ,← ih hi]
    exact integral_add ha hb h

theorem integral_near (hf : Fit F) (hw : Room.Proper F w)
    (h : IntegrableOn f (near F N w K) μ) :
    (∫ y in near F N w K, f y ∂μ) =
      ∑ i ∈ pointSet w, ∑ n ∈ Finset.range K, ∫ y in Annulus.close F N (tipAt w i) n, f y ∂μ := by
  have hp (i : ℕ) (hi : i ∈ pointSet w) : IntegrableOn f (collar F N (tipAt w i) K) μ :=
    h.mono_set fun _ hx => Set.mem_iUnion₂.mpr ⟨i,hi,hx⟩
  refine (integral_biUnion_finset _ (fun _ _ => measurable_ring ..)
    (fun _ hi _ hj hne => collars_disjoint hf hw hi hj hne N K) hp).trans ?_
  exact Finset.sum_congr rfl fun i hi => integral_close (hp i hi)

theorem integral (hf : Fit F) (he : Room.Enclosure F p.1 p.2)
    (h : IntegrableOn f (domain F N p K T) μ) :
    (∫ y in domain F N p K T, f y ∂μ) =
      (∫ y in bulk F N p, f y ∂μ) +
      (∑ i ∈ pointSet p.1, ∑ n ∈ Finset.range K,
        ∫ y in Annulus.close F N (tipAt p.1 i) n, f y ∂μ) +
      ∑ n ∈ Finset.range T, ∫ y in Annulus.remote F N p n, f y ∂μ := by
  rw [partition hf he] at h ⊢
  have h₁ := h.mono_set Set.subset_union_left
  have h₂ := h.mono_set Set.subset_union_right
  have h₃ := h₁.mono_set Set.subset_union_left
  have h₄ := h₁.mono_set Set.subset_union_right
  rw [setIntegral_union (central_far hf he N K T) (measurable_ring ..) h₁ h₂,
    setIntegral_union (bulk_near F N p K) (measurable_near ..) h₃ h₄,
    integral_near hf he.proper h₄,integral_remote (p := p) h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Drive.Region
end
