module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Separate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.Removal

/-! Long edges in a protected part of the physical plan.
An annular test is needed only at one of the roots covered by the
complete mesh. Tuples outside this range use the removal test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable (N : Nets) (W : Grid.Window) (ν : Grid.Law) (r : ℕ)
    {ω : Sample} {k : Label} {S : Finset Label} {n : ℕ} {E : ℝ}

def Spans (ω : Sample) (q : Fin n → Label) : Prop :=
  ∃ u v, N.width < radius (N.point ω (q u) - N.point ω (q v))

theorem layer_spans (s : ↥S) (q : Fin n → ↥S)
    (hf : Trim.far (N.layerRow W ν r ω k (!k.1) S s) (N.depth k.1) q) :
    N.Spans ω (fun t => q t) := by
  obtain ⟨_, η, hη⟩ := hf
  by_contra h
  apply hη
  intro i j
  change Critical.Interaction.radius
    ((N.row W ν r ω k S s).pos (q i) - (N.row W ν r ω k S s).pos (q j)) ≤ N.depth k.1
  rw [N.row_pos, N.row_pos, ← smul_sub, sub_sub_sub_cancel_right,
    Geometry.interaction_radius, Geometry.radius_smul (inv_pos.mpr (N.length_pos _)).le,
    inv_mul_le_iff₀ (N.length_pos _), depth, mul_div_cancel₀ _ (N.length_pos _).ne']
  exact not_lt.mp (fun h' => h ⟨i,j,h'⟩)

theorem span_from {q : Fin n → Label} (hs : N.Spans ω q) (i : Fin n) :
    ∃ j, N.width / 4 < ‖N.point ω (q j) - N.point ω (q i)‖ := by
  obtain ⟨u, v, huv⟩ := hs
  by_contra! h
  have ht := h v
  rw [norm_sub_rev] at ht
  have hh := norm_sub_le_norm_sub_add_norm_sub (N.point ω (q u)) (N.point ω (q i))
    (N.point ω (q v))
  exact huv.not_ge ((Scaling.Collision.Ring.radius_le_two_norm _).trans (by linarith [h u]))

/-- The two spin sets are separated by an annulus of radii 3 and 40
in the corresponding fraction of the cutoff width. -/
def ShellBudget (ω : Sample) (k : Label) (S : Finset Label) (E : ℝ) : Prop :=
  ∀ i ∈ N.cut ω k, ∀ δ, shellScale δ →
    N.edgeBudget W ν r ω k (!k.1) S (N.band r ω i δ true) (N.band r ω i δ false) E

/-- A single separated index gives a test for every axis choice.
Its two windows may occur in either order. -/
def SplitTest (ω : Sample) (k : Label) (S : Finset Label) (s : ↥S) (n : ℕ) (E : ℝ) : Prop :=
  ∀ i ∈ N.cut ω k, ∀ δ, shellScale δ → ∀ (side : Bool) (q : Fin n → ↥S) (l : Fin n),
    N.footprint r ω (q l) ⊆ N.band r ω i δ side →
    (∀ t, t ≠ l → N.footprint r ω (q t) ⊆ N.band r ω i δ (!side)) →
    ∀ b, (∫ η, Trim.distance (N.layerRow W ν r ω k (!k.1) S s η) ν q b l
      ∂Height.law.toMeasure) ≤ E

theorem splitTest_of_budget (s : ↥S) (n : ℕ) (hE : 0 ≤ E)
    (hb : N.ShellBudget W ν r ω k S E) : N.SplitTest W ν r ω k S s n E := by
  intro i hi δ hδ side q l ha ht
  have h := hb i hi δ hδ
  refine N.layer_distance W ν r ω k (!k.1) S s q l ha ht hE ?_
  cases side
  · exact N.edgeBudget_symm W ν r ω k (!k.1) S _ _ h
  exact h

theorem layer_split_of_test (hM : ∀ b, 65536 ≤ N.depth b)
    (s : ↥S) (q : Fin n → ↥S) (hn : n ≤ 3) (hs : N.Spans ω (fun t => q t))
    (i : Fin n) (hi : (q i).val ∈ N.cut ω k)
    (hb : N.SplitTest W ν r ω k S s n E) :
    Trim.Split Height.law.toMeasure (N.layerRow W ν r ω k (!k.1) S s) ν q E := by
  obtain ⟨j, hj⟩ := N.span_from hs i
  let z := fun t => ‖N.point ω (q t) - N.point ω (q i)‖
  have h₀ : z i = 0 := by simp [z]
  have hw : 0 < N.width := by linarith [N.width_four]
  obtain ⟨δ, hδ, l, hl⟩ := separate_distances hn hw z h₀ hj
  have h := hb _ hi _ hδ
  refine ⟨l, ?_⟩
  rcases hl with ⟨ha, ht⟩ | ⟨ha, ht⟩
  · exact h true q l (N.band_inner hM hδ ha)
      (fun t he => N.band_outer hM hδ (ht t he))
  exact h false q l (N.band_outer hM hδ ha)
    (fun t he => N.band_inner hM hδ (ht t he))

theorem layer_split (hM : ∀ b, 65536 ≤ N.depth b)
    (s : ↥S) (q : Fin n → ↥S) (hn : n ≤ 3) (hs : N.Spans ω (fun t => q t))
    (i : Fin n) (hi : (q i).val ∈ N.cut ω k) (hE : 0 ≤ E)
    (hb : N.ShellBudget W ν r ω k S E) :
    Trim.Split Height.law.toMeasure (N.layerRow W ν r ω k (!k.1) S s) ν q E :=
  N.layer_split_of_test W ν r hM s q hn hs i hi (N.splitTest_of_budget W ν r s n hE hb)

theorem layer_change_of_test (hM : ∀ b, 65536 ≤ N.depth b) (s : ↥(N.enlarged ω k))
    (t : ↥(N.patch ω k)) (hn : n ≤ 3)
    (hb : N.SplitTest W ν r ω k (N.enlarged ω k) s n E)
    (hb' : N.SplitTest W ν r ω k (N.patch ω k) t n E)
    (hf : ∀ q : Fin n → ↥(N.patch ω k),
      (∀ u, N.footprint r ω (q u) ⊆ N.zone r ω k false) → ∀ b,
      (∫ η, Trim.variation (N.layerRow W ν r ω k (!k.1) (N.enlarged ω k) s η)
        (N.layerRow W ν r ω k (!k.1) (N.patch ω k) t η) (N.oldEntry ω k) ν q b
        ∂Height.law.toMeasure) ≤ E) :
    Trim.MeanChange Height.law.toMeasure
      (N.layerRow W ν r ω k (!k.1) (N.enlarged ω k) s)
      (N.layerRow W ν r ω k (!k.1) (N.patch ω k) t)
      (N.oldEntry ω k) ν (N.depth k.1) n E := by
  constructor
  · rintro q hq ⟨u, hu⟩
    have hk : (q u).val = k := by
      have hx : (q u).val ∉ N.patch ω k := fun hx => hu ⟨⟨_,hx⟩,rfl⟩
      exact Finset.eq_of_mem_insert_of_notMem (q u).property hx
    exact N.layer_split_of_test W ν r hM s q hn (N.layer_spans W ν r s q hq) u
      (by rw [hk]; exact N.cut_self ω k) hb
  intro q hq
  by_cases hi : ∃ i, (q i).val ∈ N.cut ω k
  · obtain ⟨i, hi⟩ := hi
    have hm := N.layer_spans W ν r t q hq
    exact Or.inr ⟨N.layer_split_of_test W ν r hM s (N.oldEntry ω k ∘ q) hn hm i hi hb,
      N.layer_split_of_test W ν r hM t q hn hm i hi hb'⟩
  apply Or.inl
  refine hf q ?_
  intro u x hx
  exact (N.outer_zone _ _ _ _).mpr
    ⟨(N.mem_footprint.mp hx).1, N.omitted_outside (fun h => hi ⟨u,h⟩) hx⟩

theorem layer_change (hM : ∀ b, 65536 ≤ N.depth b) (s : ↥(N.enlarged ω k))
    (t : ↥(N.patch ω k)) (hn : n ≤ 3) (hE : 0 ≤ E)
    (hb : N.ShellBudget W ν r ω k (N.enlarged ω k) E)
    (hb' : N.ShellBudget W ν r ω k (N.patch ω k) E)
    (hf : N.farBudget W ν r ω k E) :
    Trim.MeanChange Height.law.toMeasure
      (N.layerRow W ν r ω k (!k.1) (N.enlarged ω k) s)
      (N.layerRow W ν r ω k (!k.1) (N.patch ω k) t)
      (N.oldEntry ω k) ν (N.depth k.1) n E :=
  N.layer_change_of_test W ν r hM s t hn (N.splitTest_of_budget W ν r s n hE hb)
    (N.splitTest_of_budget W ν r t n hE hb')
    (fun q hq => N.layer_variation W ν r ω k s t q hq hE hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
