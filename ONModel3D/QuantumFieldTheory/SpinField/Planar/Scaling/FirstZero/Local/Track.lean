module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local.Product

/-! Transfer a visible mark to a second law using the common two-point
prices. The same ultrafilter selects both coefficient tables, so the
identity of entire products determines each finite convolution. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local

open Critical Collision Pencil Filter QFTInfra.Foundation
open scoped Topology

variable {μ η : FieldLaw 2} {D : Set (Point 2)} {T : RealTest →ₗ[ℝ] RealTest}
    {Δ : ℝ} {A B : Source} {ε : ℝ}

private theorem visible_row {f : ℕ → RealTest} {U : Ultrafilter ℕ} {a : Pencil.Data}
    (ht : Tracks (U : Filter ℕ) μ B f a) (hm : RegularLaw μ) (hb : Valid B)
    (hf : ∀ j, Window (f j)) (hp : 0 < first μ B) {c : ℝ} (hc : 0 < c)
    (hs : ∀ᶠ j in (U : Filter ℕ), c ≤ ‖response μ B (f j) (position μ B)‖) :
    row a 1 (position μ B) ≠ 0 := by
  have hw := norm_pos_iff.mpr (position_ne hp)
  have hn := ht.nonzero hm hb hf (m := 0) (z := position μ B) (mul_pos hw hc)
    (hs.mono fun i hi => by
      simp only [Pencil.slope, iteratedDeriv_zero, norm_mul]
      exact mul_le_mul_of_nonneg_left hi hw.le)
  rw [iteratedDeriv_zero] at hn
  exact right_ne_zero_of_mul hn

theorem Match.marked (h : Match μ η D T Δ) (ha : SupportedIn D A) (he : Common μ η D T A ε)
    (hb : B ∈ patch D A ε) (hp : 0 < first μ B)
    {f : ℕ → RealTest} {x : Point 2} (hf : Concentrates f x) (hi : ∀ j, Inside D (f j))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop) {c : ℝ} (hc : 0 < c)
    (hs : ∀ᶠ j in (U : Filter ℕ), c ≤ ‖response μ B (f j) (position μ B)‖) (n : ℕ) :
    Tendsto (fun j => discrepancy μ η T B n (f j)) (U : Filter ℕ) (𝓝 0) := by
  have hB := supported_of_patch ha hb
  have hT := h.valid hB
  have hg : ∀ j, Window ((T ∘ f) j) := fun j => h.maps (hi j)
  have hpr : ∀ᶠ j in (U : Filter ℕ),
      Pencil.price μ (f j) (B 1) = Pencil.price η ((T ∘ f) j) ((T ∘ B) 1) :=
    Eventually.of_forall fun j => h.prices (hi j) (hB.inside 1)
  obtain ⟨a,ht⟩ := track_point U h.left h.unit h.lower h.upper hB.valid hf
  have hbound := (ht.price.congr' hpr).eventually_le_const (lt_add_one _)
  obtain ⟨b,ht'⟩ := tracks U h.right hT (Eventually.of_forall hg) hbound
  have hthin := ht.thin h.left hB.valid hf.window ((h.square x f hf _ (hB.valid 1)).mono_left hu)
  have hrow := visible_row ht h.left hB.valid hf.window hp hc hs
  have hid := ht.identity ht' h.left hB.valid hf.window h.right hT hg hthin hp hrow
    (fun j => he.vary_eq hb (hi j)) hpr
  obtain ⟨_,hl⟩ := ht.bounded h.left hB.valid hf.window
  obtain ⟨_,hr⟩ := ht'.bounded h.right hT hg
  have hz := cross_zero (a := coefficient μ B) (b := coefficient η (T ∘ B))
    (j := fun i => a i 1) (k := fun i => b i 1)
    (fun w => (series_hasSum h.left hB.valid w).summable)
    (fun w => (series_hasSum h.right hT w).summable)
    (fun w => (hl.bound.row_hasSum hl.nonneg 1 w).summable)
    (fun w => (hr.bound.row_hasSum hr.nonneg 1 w).summable) hid n
  rw [← hz]
  unfold discrepancy cross
  refine tendsto_finsetSum _ fun i _ => ?_
  exact ((ht (n-i) 1).const_mul _).sub ((ht' (n-i) 1).const_mul _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local
