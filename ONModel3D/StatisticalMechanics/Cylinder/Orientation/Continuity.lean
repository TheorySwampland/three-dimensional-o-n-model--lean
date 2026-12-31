module

public import ONModel3D.StatisticalMechanics.Cylinder.Orientation.Difference
public import ONModel3D.StatisticalMechanics.Cylinder.Observe.Definition
import ONModel3D.StatisticalMechanics.Cylinder.Angular.Radial
import Mathlib.Tactic

/-! Continuity of the common frame at the selected pole. On the
embedded Gaussian law the normalized difference is already transverse. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Orientation

open Direction (north layerMean)
open Vacuum (orthogonal)
open Mehler (Label)
open Reading (Full Pair)
open Filter
open scoped Topology InnerProductSpace BoundedContinuousFunction

variable {N : ℕ+} {m : ℝ} {S : Finset Label}

def axis (N : ℕ+) (m : ℝ) : SpinSpace N := m • (north N).val

def center (N : ℕ+) (m : ℝ) : Pair N := (axis N m,axis N m)

theorem norm_axis (N : ℕ+) (hm : 0 < m) : ‖axis N m‖ = m := by
  rw [axis,norm_smul,Real.norm_of_nonneg hm.le,norm_eq_of_mem_sphere,mul_one]

theorem axis_ne (N : ℕ+) (hm : 0 < m) : axis N m ≠ 0 :=
  norm_ne_zero_iff.mp ((norm_axis N hm).trans_ne hm.ne')

theorem unit_axis (N : ℕ+) (hm : 0 < m) : Frame.unit (axis N m) = north N := by
  apply Subtype.ext
  apply smul_right_injective _ hm.ne'
  exact (congrArg (· • (Frame.unit (axis N m)).val) (norm_axis N hm).symm).trans
    (Frame.recover (axis N m))

theorem near (N : ℕ+) (hm : 0 < m) : ∀ᶠ p in 𝓝 (center N m), p.1 ≠ 0 ∧ p.2 ≠ 0 :=
  (continuous_fst.continuousAt.eventually (eventually_ne_nhds (axis_ne N hm))).and
    (continuous_snd.continuousAt.eventually (eventually_ne_nhds (axis_ne N hm)))

variable {ι : Type*} {l : Filter ι}

private theorem rotate_limit {g : ι → GroupO N} {G : GroupO N}
    {v : ι → Pair N} {w : Pair N} (hg : Tendsto g l (𝓝 G)) (hv : Tendsto v l (𝓝 w)) :
    Tendsto (fun i => rotate (g i) (v i)) l (𝓝 (rotate G w)) :=
  (Reading.tendsto_orthogonal hg hv.fst_nhds).prodMk_nhds
    (Reading.tendsto_orthogonal hg hv.snd_nhds)

theorem orient_limit (hm : 0 < m) {u : ι → Pair N} {v : ι → Full N S} {w : Full N S}
    (hu : Tendsto u l (𝓝 (center N m))) (hv : Tendsto v l (𝓝 w)) :
    Tendsto (fun i => orient m (u i) (v i)) l (𝓝 (orient m (center N m) w)) := by
  have hx : Tendsto (fun i => Frame.unit (u i).1) l (𝓝 (Frame.unit (axis N m))) :=
    (Angular.continuousAt_unit (axis_ne N hm)).tendsto.comp hu.fst_nhds
  have hg : Tendsto (fun i => Gauge.adjust (Frame.unit (u i).1)) l
      (𝓝 (Gauge.adjust (Frame.unit (axis N m)))) := by
    rw [unit_axis N hm] at hx ⊢
    exact (Gauge.continuous_adjust N).tendsto.comp hx
  have hp : 0 < ‖axis N m‖ := hm.trans_eq (norm_axis N hm).symm
  have hy : Tendsto (fun i => increment m (u i).1 (u i).2 (v i).1) l
      (𝓝 (increment m (axis N m) (axis N m) w.1)) :=
    (tendsto_const_nhds.div hu.snd_nhds.norm hp.ne').smul
      (hv.fst_nhds.sub ((((hu.snd_nhds.add hu.fst_nhds).inner hv.fst_nhds).div
        (hu.snd_nhds.norm.add hu.fst_nhds.norm) (add_pos hp hp).ne').smul
          (continuous_subtypeVal.continuousAt.tendsto.comp hx)))
  refine (Reading.tendsto_orthogonal hg hy).prodMk_nhds (tendsto_pi_nhds.mpr fun k => ?_)
  have hk := tendsto_pi_nhds.mp hv.snd_nhds k
  exact (rotate_limit hg hk.fst_nhds).prodMk_nhds (rotate_limit hg hk.snd_nhds)

theorem orient_embed (hm : 0 < m) (w : Truncation.Space N S) :
    orient m (center N m) (Observe.embed w) = Observe.embed w := by
  have hz : ⟪axis N m, (Observe.embed w).1⟫_ℝ = 0 := by
    rw [axis,real_inner_smul_left,real_inner_comm]
    simp [north,EuclideanSpace.inner_single_right,Observe.embed,Chart.pack_zero]
  have hi : increment m (axis N m) (axis N m) (Observe.embed w).1 = (Observe.embed w).1 := by
    rw [increment,inner_add_left,hz,zero_add,zero_div,zero_smul,sub_zero,norm_axis N hm,
      div_self hm.ne',one_smul]
  simp only [orient,center,unit_axis N hm,Gauge.adjust_north,hi,Gauge.orthogonal_one,rotate]

def test (hm : 0 < m) (f : Full N S →ᵇ ℝ) : Full N S →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun w => f (orient m (center N m) w))
    (continuous_iff_continuousAt.mpr fun _ =>
      (f.continuous.tendsto _).comp (orient_limit hm tendsto_const_nhds tendsto_id))
    ‖f‖ (fun _ => f.norm_coe_le_norm _)

theorem test_embed (hm : 0 < m) (f : Full N S →ᵇ ℝ) (w : Truncation.Space N S) :
    test hm f (Observe.embed w) = f (Observe.embed w) :=
  congrArg f (orient_embed hm w)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Orientation
end
