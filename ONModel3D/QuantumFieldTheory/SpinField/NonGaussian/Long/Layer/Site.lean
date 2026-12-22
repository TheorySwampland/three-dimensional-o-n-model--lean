module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Layer.Count

/-! Group the old endpoints by their fine lattice cell. Each label accounts for at most one full cell volume, including the endpoints at the half-open boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long

open Budget MeasureTheory Filter
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height
open Height.Wave hiding Table
open Height.Experiment
open scoped ENNReal Topology
namespace Layer

variable {p : Layer} {j h t u : ℕ} {b y z : Site} {x : Space}
    {ω : Table} {I : Type} {loc : I → Site} {w : List I}

open scoped Classical
variable {Λ : Finset Site} {T : Finset ↥Λ} {v : List ↥Λ}

def rescreen (p : Layer) (loc : I → Site) (h j : ℕ) (ω : Table) (w : List I) (b : Site) :=
  {c : Coeff | p.replace h ω c ∈ p.event loc j b w}

theorem Valid.support (hp : p.Valid) (hj : j ≤ p.k) (hf : p.fine j)
    (he : (p.rescreen loc h j ω w b).Nonempty) :
    p.near j b ∧ p.arrives loc j w b := by
  obtain ⟨c,hc⟩ := he
  obtain ⟨hn,hw⟩ := hc hf
  exact ⟨hn,(hp.common_of_passes hj hn hw).arrives⟩

theorem Valid.same (hp : p.Valid) (hj : j ≤ p.k) (hf : p.fine j)
    (hb : tile (p.index j) b = tile (p.index j) z) :
    p.rescreen loc h j ω w b ⊆ p.choices loc h j ω w z := by
  intro c hc
  obtain ⟨hn,hw⟩ := hc hf
  exact (common.congr hb).mp (hp.common_of_passes hj hn hw)

theorem Valid.fibre (hp : p.Valid) (hj : j ≤ p.k) (hf : p.fine j)
    (h : ℕ) (ω : Table) (v : List ↥Λ) (b : Site)
    (he : ∀ x ∈ T, tile (p.index j) x.val = tile (p.index j) b) :
    (∑ x ∈ T, Normal.law (p.rescreen Subtype.val h j ω v x.val)) ≤
      ENNReal.ofReal (p.size j ^ 3) * Normal.law (p.choices Subtype.val h j ω v b) := by
  refine (Finset.sum_le_sum fun x hx => measure_mono (hp.same (loc := Subtype.val)
    (ω := ω) (h := h) (w := v) hj hf (he x hx)) (μ := Normal.law)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_left
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (by unfold size; exact_mod_cast Local.tile_card he)

theorem Valid.site_count (hp : p.Valid) (ht : t ≤ j) (hh : h ≤ t) (hh' : h < j)
    (hj : j ≤ p.k) (hf : p.fine j) (ω : Table) (v : List ↥Λ)
    (hy : ∀ i ∈ T, dist i.val y ≤ 4*p.size t) :
    ∑ i ∈ T, Normal.law (p.rescreen Subtype.val h j ω v i.val) ≤
      ENNReal.ofReal (p.size j ^ 3) *
        ENNReal.ofReal (angular p.K p.δ * (p.k:ℝ)^2 * (p.size t / p.size j)^2) := by
  let f := fun i : ↥Λ => tile (p.index j) i.val
  let A := fun i : ↥Λ => p.rescreen Subtype.val h j ω v i.val
  let U := T.filter fun i => (A i).Nonempty
  have hsub : U ⊆ T := Finset.filter_subset _ _
  have ha (i) (hi : i ∈ U) := hp.support hj hf
    (loc := Subtype.val) (w := v) (b := i.val) (h := h) (ω := ω) (Finset.mem_filter.mp hi).2
  have hs : Set.SurjOn f (U : Set ↥Λ) (↑(U.image f) : Set Site) := fun _ hd =>
    Finset.mem_image.mp hd
  obtain ⟨P,hu,hi,he⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn _ _ hs
  have hcount := hp.count (loc := Subtype.val) (w := v) ht hh hh' hj hf
    (fun i hx => (ha i (hu hx)).1) (fun i hx => (ha i (hu hx)).2)
    (fun i hx => hy i (hsub (hu hx))) hi ω
  change (∑ i ∈ T, Normal.law (A i)) ≤ _
  rw [← Finset.sum_subset hsub (by
    intro i ht hn
    have hz : A i = ∅ := Set.not_nonempty_iff_eq_empty.mp fun h => hn (Finset.mem_filter.mpr ⟨ht,h⟩)
    rw [hz,measure_empty])]
  refine le_trans ?_ (mul_le_mul_right hcount _)
  have hsum : (∑ d ∈ P.image f,
      ∑ x ∈ U.filter (fun i => f i = d), Normal.law (A x)) =
        ∑ x ∈ U, Normal.law (A x) := by
    rw [he]
    exact Finset.sum_fiberwise_of_maps_to (fun i h => Finset.mem_image.mpr ⟨i,h,rfl⟩) _
  rw [← hsum,Finset.sum_image hi,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hp.fibre hj hf h ω v i.val fun _ hx =>
    (Finset.mem_filter.mp hx).2

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long
end
