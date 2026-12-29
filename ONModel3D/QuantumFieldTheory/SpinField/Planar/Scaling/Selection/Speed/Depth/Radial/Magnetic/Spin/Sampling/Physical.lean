module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Sum

/-! Translated local representatives of the weighted field sum agree almost everywhere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin

open Filter MeasureTheory Critical Letter.Packet.Field
open Letter.Packet.Field.Annulus (Local)
open Equator.Rigid (normalizedLaw)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (mem_move_box)
open Stress.Fixed.Construction.Mesh.Root.Pulse.Far (norm_integer)
open StatisticalMechanics (move)
open scoped Classical

private theorem node_fit (L : ℕ) (i : Site) : node L i = embed (L • i) := by
  funext k
  simp [node, embed, nsmul_eq_mul]

/-- At integer coarse spacing the boxes centered at distinct lattice sites are disjoint. -/
theorem disjoint_lattice_boxes {n L : ℕ} (hL : 2*n < L) :
    Pairwise fun i j : Site => Disjoint (move (L • i) (box n)) (move (L • j) (box n)) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro x hi hj
  have hL' : (n : ℝ) + n < L := by exact_mod_cast (show n + n < L by simpa [two_mul] using hL)
  obtain ⟨k, hk⟩ := norm_integer (i-j)
  have hk₀ : 1 ≤ k := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro h
    apply hij
    exact sub_eq_zero.mp (norm_eq_zero.mp (by simpa [h] using hk))
  have hdist : (L : ℝ) ≤ dist (L • i) (L • j) := by
    rw [contactTile_dist (show 0 < L by omega), hk]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hk₀)
  have hu := (mem_move_box (L • i) x n).mp hi
  have hv := (mem_move_box (L • j) x n).mp hj
  have hh : dist (L • i) (L • j) ≤ (n : ℝ) + n := by
    calc
      _ ≤ dist x (L • i) + dist x (L • j) := by
        simpa only [dist_comm (L • i) x] using dist_triangle (L • i) x (L • j)
      _ ≤ _ := add_le_add (by simpa only [dist_eq_norm] using hu)
        (by simpa only [dist_eq_norm] using hv)
  exact hL'.not_ge (hdist.trans hh)

variable {Q : FieldLaw 2} {Δ : ℝ} {r : Spacing}
    (s : Letter.Packet.Field.Radial.System Q Δ) {H : Field 2 → ℝ}

private theorem movedAt_ae (h : Local r H) (L : ℕ) (i : Site) :
    ⇑(movedAt s (h.vector s).val L i) =ᵐ[(normalizedLaw Q).toMeasure]
      H ∘ Meet.Restart.shift (L • i) := by
  let hp := Annulus.move_preserving s.normalized (node L i)
  have hm : Annulus.move (node L i) = Meet.Restart.shift (L • i) := by
    rw [node_fit]
    rfl
  rw [← hm]
  change ⇑(Lp.compMeasurePreserving (Annulus.move (node L i)) hp (h.vector s).val) =ᵐ[_] _
  exact (Lp.coeFn_compMeasurePreserving (h.vector s).val hp).trans
    (hp.quasiMeasurePreserving.ae_eq_comp (h.represents s))

theorem weighed_ae (h : Local r H) (L : ℕ) (a : ℕ → Site → ℝ) (N : ℕ) :
    ⇑(weighed s (h.vector s).val L a N) =ᵐ[(normalizedLaw Q).toMeasure]
      fun ω => side N ^ (Δ-3) * ∑ i ∈ box N, a N i * H (Meet.Restart.shift (L • i) ω) := by
  let u (i : Site) := a N i • movedAt s (h.vector s).val L i
  have hterm (i : Site) : ⇑(u i) =ᵐ[(normalizedLaw Q).toMeasure]
      fun ω => a N i * H (Meet.Restart.shift (L • i) ω) := by
    refine (Lp.coeFn_smul _ _).trans ?_
    filter_upwards [movedAt_ae s h L i] with ω hω
    simpa only [Pi.smul_apply, smul_eq_mul, Function.comp_apply] using congrArg (a N i * ·) hω
  have hterms := (eventually_all_finset (box N)).mpr fun i _ => hterm i
  unfold weighed
  refine (Lp.coeFn_smul _ _).trans ?_
  filter_upwards [Lp.coeFn_fun_finsetSum (box N) u, hterms] with ω hω ht
  change side N ^ (Δ-3) * (∑ i ∈ box N, u i) ω =
    side N ^ (Δ-3) * ∑ i ∈ box N, a N i * H (Meet.Restart.shift (L • i) ω)
  rw [hω]
  exact congrArg (side N ^ (Δ-3) * ·) (Finset.sum_congr rfl ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin
end
