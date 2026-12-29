module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Excise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Interpolation

/-! For zero root derivative the entire interaction sum has a
finite exterior representative up to rapidly summable error in all
moments. A single sequence of outer radii works at every order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer

open Reference Reading Reading.Orbit MeasureTheory Finset Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical ENNReal Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} (hk : K.push q = q)
    (hh : Homogeneous q)

open StatisticalMechanics LocalTest
open Reading.Orbit renaming weight → stageWeight
open Reading.Orbit.Insertion (Moderate Close Supported moment moment_nonneg small_of_one)

def projectAway (W : Finset Site) (n : ℕ) (h : regular hk) : regular hk :=
  ⟨(source hk).localize (box n \ W) h.val,
    supported_regular hk (N := n+1)
      ((source hk).localize_large (show box n \ W ⊆ box n from sdiff_subset) h.val)⟩

theorem projectAway_supported (W : Finset Site) (n : ℕ) (h : regular hk) :
    Supported (box n \ W) (projectAway hk W n h) :=
  (source hk).localize_large (Subset.refl _) h.val

theorem projectAway_moment (W : Finset Site) (n p : ℕ) (hp : 2 ≤ p) (h : regular hk) :
    moment p (projectAway hk W n h) ≤ moment p h :=
  ENNReal.toReal_mono (regular_moment h p).ne
    (localize_moment hk (box n \ W) h.val p (by omega))

theorem choose_outer (W : Finset Site) (f : regular hk)
    (hf : ∀ i ∈ W, condition q i f.val = f.val) (D : ℕ) :
    ∃ n : ℕ, D ≤ n ∧ moment 1 (f - projectAway hk W n f) ≤ (1/2:ℝ)^D := by
  have ht := tendsto_iff_dist_tendsto_zero.mp (excise hk f hf)
  obtain ⟨n,hn,hg⟩ := ((eventually_ge_atTop (D+1)).and
    (ht.eventually_le_const (by positivity : (0:ℝ) < (1/2:ℝ)^D))).exists
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [show cubes.box (n+1) = box n from rfl] at hg
  refine ⟨n,by omega,le_trans ?_ hg⟩
  rw [dist_comm,dist_eq_norm,Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp _).ne (eLpNorm_le_eLpNorm_of_exponent_le
    (by norm_num : ((1:ℕ):ℝ≥0∞) ≤ 2))

theorem outer (e : Estimates hk) {h : regular hk} (hz : gradient hh e 0 h = 0) :
    ∃ (Y : ℕ → regular hk) (N : ℕ → ℕ), Moderate Y ∧ Close (region hk hh h) Y ∧
      ∀ D, Supported (box (N D) \ box (D/2)) (Y D) := by
  let H := adjusted hk hh h
  choose N _ hN using (fun D => choose_outer hk (box (D/2)) (H D)
    (fun _ hi => adjusted_fixed hk hh e hz hi) D)
  let Y := fun D => projectAway hk (box (D/2)) (N D) (H D)
  have hH : Moderate H := adjusted_moderate hk hh h
  have hY : Moderate Y := by
    intro p hp
    obtain ⟨d,C,hC,h⟩ := hH p hp
    exact ⟨d,C,hC,h.mono fun D hd => (projectAway_moment hk _ _ p hp (H D)).trans hd⟩
  refine ⟨Y,N,hY,(adjusted_close hk hh h).symm.trans ?_,
    fun D => projectAway_supported hk _ _ _⟩
  refine small_of_one (hH.sub hY) fun d => ?_
  refine Summable.of_nonneg_of_le
    (fun _ => mul_nonneg (zero_le_one.trans (weight_one ..)) (moment_nonneg ..))
    (fun D => mul_le_mul_of_nonneg_left (hN D) (zero_le_one.trans (weight_one ..)))
    (weight_sum d (by norm_num : (0:ℝ) < 1/2) (by norm_num))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer
end
