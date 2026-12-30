module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length

/-! Uniform single-bond control on the rows. The outer distance is
chosen first. The mesh threshold can depend on it, and the estimate
holds for all lattice dipoles in the specified annulus. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid

open Critical Collision Filter MeasureTheory NonGaussian
open Critical.Interaction (radius)
open Heat.Kernel (Pair Position)
open Reheat (profile)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {hS : IsRawField S} {p : RealTest}
    {u : ℕ → ℕ} {P Q : FieldLaw 2} {t η ε : ℝ}

theorem compact_annulus (N : ℕ) (s : ℝ) : IsCompact {d : Position | Annulus N s d} := by
  let K := Set.Icc (s/(N+1)) (s*(N+1))
  have hc : IsClosed K := isClosed_Icc
  have he : {d : Position | Annulus N s d} =
      (fun d : Position => radius d.1) ⁻¹' K ∩
      (fun d : Position => radius d.2) ⁻¹' K ∩
      (fun d : Position => radius (d.1-d.2)) ⁻¹' K := by
    ext d
    exact ⟨fun h => ⟨⟨h.left,h.right⟩,h.gap⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
  have hclosed : IsClosed {d : Position | Annulus N s d} := by
    rw [he]
    exact ((hc.preimage (radius_continuous.comp continuous_fst)).inter
      (hc.preimage (radius_continuous.comp continuous_snd))).inter
        (hc.preimage (radius_continuous.comp (continuous_fst.sub continuous_snd)))
  refine (isCompact_closedBall (0 : Position) (s*(N+1))).of_isClosed_subset hclosed ?_
  intro d hd
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
  exact max_le ((norm_le_radius d.1).trans hd.left.2) ((norm_le_radius d.2).trans hd.right.2)

theorem uniform_bond (b : Insertion.Base ν S hS p)
    (h : HeatedLimit ν S p (Unit.T ν) t u Q P) (ht : 0 < t)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) t) atTop (𝓝 0))
    (hg : Reheat.Strict (profile P) η) (N : ℕ) (hε : 0 < ε) :
    ∃ C > (0:ℝ), ∀ᶠ s : ℝ in atTop, ∀ᶠ i : ℕ in atTop, ∀ j : Fin 3, ∀ x : Pair,
      Annulus N s (locate (reciprocal (u i) (h.pos i)) x) →
        |bond h i x j| ≤ C * s ^ (-3+ε) := by
  obtain ⟨C,hC,hb⟩ := sensor_bound b h ht hz hg N hε
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [hb,eventually_far N] with s hs hs'
  refine eventually_all.mpr fun j => ?_
  by_contra hbad
  obtain ⟨k,hk,hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hbad)
  push Not at hbad
  choose x hx hbad using hbad
  obtain ⟨d,hd,φ,hφ,hl⟩ := (compact_annulus N s).tendsto_subseq
    (x := fun i => locate (reciprocal (u (k i)) (h.pos _)) (x i)) hx
  change Annulus N s d at hd
  have hlim := bond_limit b h ht hz hg (hd.distinct hs') (hd.off hs')
    (x := x ∘ φ) (hk.comp hφ.tendsto_atTop) hl j
  have hp := hs'.positive
  have hlow := ge_of_tendsto' hlim.abs fun i => (hbad (φ i)).le
  exact ((mul_lt_mul_of_pos_right (lt_add_one C)
    (Real.rpow_pos_of_pos hp (-3+ε))).not_ge (hlow.trans (hs d hd)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid
