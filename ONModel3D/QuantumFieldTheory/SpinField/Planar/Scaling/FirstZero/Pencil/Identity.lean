module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil.Affine

/-! Continue the common first zero in the marked direction. At zero
radial parameter the continued equation saturates the trace bound of
the second pencil. Hence one affine limit suffices for both laws. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil

open Critical Collision Branch Filter
open scoped Topology

variable {ι : Type*} {L : Filter ι} [L.NeBot] {μ η : FieldLaw 2} {A B : Source}
  {f g : ι → RealTest} {c d : Data}

theorem row_at_zero (c : Data) (k : ℕ) : row c k 0 = c 0 k := by
  rw [row, tsum_eq_single 0]
  · simp
  · intro j hj
    rw [zero_pow hj, mul_zero]

theorem Tracks.identity (ht : Tracks L μ A f c) (hu : Tracks L η B g d)
    (hm : RegularLaw μ) (ha : Valid A) (hf : ∀ i, Window (f i))
    (hn : RegularLaw η) (hb : Valid B) (hg : ∀ i, Window (g i))
    (hs : Thin c) (hp : 0 < first μ A) (hsl : row c 1 (position μ A) ≠ 0)
    (he : ∀ i, ∀ᶠ t in 𝓝[>] (0:ℝ),
      first μ (vary A (f i) t) = first η (vary B (g i) t))
    (hpr : ∀ᶠ i in L, Pencil.price μ (f i) (A 1) = Pencil.price η (g i) (B 1)) :
    ∀ w, series η B w * row c 1 w = series μ A w * row d 1 w := by
  have hF := ht.converges hm ha hf
  rw [ht.affine hm ha hf hs] at hF
  have hd := ht.regular hm ha hf
  have hbr := affine_limit (fun i => entire_value hm ha (hf i))
    (fun i => entire_value hn hb (hg i)) (series_entire hm ha) hd
    (at_position hm ha hp) hsl (fun i => (ray_zero hm ha (hf i) _).trans
      (at_position hm ha hp)) hF (hu.converges hn hb hg)
    (fun i => meet_position hm ha (hf i) hp hn hb (hg i) (he i))
  obtain ⟨_,hc⟩ := ht.bounded hm ha hf
  obtain ⟨_,hq⟩ := hu.bounded hn hb hg
  have hpos := hc.trace_pos hsl
  have heq := tendsto_nhds_unique_of_eventuallyEq ht.price hu.price hpr
  have hdz : Thin d := by
    apply hq.at_trace (hpos.trans_eq heq)
    have h0 : row c 1 0 ≠ 0 := by
      rw [row_at_zero,hc.trace]
      exact Complex.ofReal_ne_zero.mpr hpos.ne'
    have eq := hbr 0 h0
    rw [series_zero hm ha, row_at_zero, hc.trace, heq, neg_div, one_div] at eq
    exact eq
  rw [hu.affine hn hb hg hdz] at hbr
  exact affine_identity (series_entire hm ha) hd (series_entire hn hb)
    (hu.regular hn hb hg) hsl hbr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil
