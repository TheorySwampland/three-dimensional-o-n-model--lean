module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Level.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Level.Arc
public import Mathlib.Order.Filter.Curry

/-! Pass from fixed depth to the full arc using the iterated filter.
This only needs scalar comparisons on a bounded part of the table.
No normed limit table has to be chosen at the intermediate depths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile

open Filter Meet Meet.Weight Residue Residue.Restriction
open scoped Topology
open Real

variable {σ Ω X V R : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup R] [NormedSpace ℝ R] {l : Filter σ}
    {S : Space Ω V R} {u A : σ → ℝ} {N : σ → ℕ}

theorem iterated {x : σ → V} {f : σ → ℕ → V}
    (h : Level l S A N x f) (hA : Tendsto A l atTop) (hN : Tendsto N l atTop) (D : ℝ) :
    Tendsto (fun z : ℕ × σ => S.mask D (x z.2) - S.mask D (f z.2 z.1))
      (atTop.curry l) (𝓝 0) := by
  obtain ⟨C,hC,c,hc,K,hK,_,_,hs,_⟩ := h
  have ht : Tendsto (fun j : ℕ => exp (-c * j)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul] using
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  have hu := ht.const_mul (K/(1-exp (-c))+K)
  rw [mul_zero] at hu
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((hu.comp tendsto_fst).mono_left curry_le_prod)
  rw [eventually_curry_iff]
  filter_upwards [eventually_ge_atTop (start C D)] with j hj
  filter_upwards [hs,hA.eventually_ge_atTop D,hN.eventually_ge_atTop j] with s hf hd hn
  rw [norm_sub_rev]
  exact (hf.cut hK hd (fun _ hi => (start_mono hC hi).trans hj) hn).bound hc hK

variable {p : σ → FormalMultilinearSeries ℝ X V}
    {f : σ → ℕ → FormalMultilinearSeries ℝ X V} {k : ℕ}
    {v : FormalMultilinearSeries ℝ ℝ X} {z : V}

theorem promote [l.NeBot] (ha : PositiveScale l u) (hr : Room l u A N)
    (he : ∀ i, Level l (S.degree X i) A N (fun s => p s i) (fun s j => f s j i))
    (h : ∀ D : ℕ, ∀ ε > (0:ℝ), ∀ᶠ j in atTop, ∀ᶠ s in l, ∀ t, S.size t ≤ D →
      ‖S.read t (((f s j).comp v).coeff k) - S.read t z‖ ≤ ε) :
    Tendsto (fun s => ((p s).comp v).coeff k) l (𝓝 z) := by
  obtain ⟨hA,hN⟩ := Residue.Depth.room_limit ha hr
  refine Residue.Depth.uncut (S := S) (Residue.Depth.arc_tail v (fun i _ =>
    (he i).decay hr)) (fun D => ?_)
  let L := (atTop : Filter ℕ).curry l
  have hc : Tendsto (fun r : ℕ × σ => S.mask D (((f r.2 r.1).comp v).coeff k))
      L (𝓝 (S.mask D z)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    rw [eventually_curry_iff]
    filter_upwards [h D _ (half_pos hε)] with j hj
    filter_upwards [hj] with s hs
    rw [dist_eq_norm,← map_sub]
    exact (S.mask_bound (half_pos hε).le fun t ht => by rw [map_sub]; exact hs t ht).trans_lt
      (half_lt_self hε)
  have hd := Residue.Depth.difference (l := L) (k := k)
    (p := fun r => (S.mask D).compFormalMultilinearSeries (p r.2))
    (q := fun r => (S.mask D).compFormalMultilinearSeries (f r.2 r.1))
    v (fun i _ => iterated (he i) hA hN D)
  have hh := hd.add hc
  simp only [linear_coeff,sub_add_cancel,zero_add] at hh
  exact fun _ hs => (eventually_curry_iff.mp (hh.eventually hs)).exists.choose_spec

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile
end
