module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Response

/-! Uniform second differences in a separated patch turn the first
differences at the center into the first differences along every
short connecting lattice path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Walk

open Filter
open scoped Topology

variable {I ι : Type*} [Fintype I] [DecidableEq I]
    {l : Filter ι} {N : ι → ℝ} {X : ι → (I → ℤ) → ℝ}
    {p : ℝ → ι → I → ℤ} {a v w : I → ℝ} {t D : ℝ}

def step (N : ℝ) (X : (I → ℤ) → ℝ) (i : I) (z : I → ℤ) :=
  N * (X (Function.update z i (z i+1)) - X z)

def Second (l : Filter ι) (N : ι → ℝ) (X : ι → (I → ℤ) → ℝ)
    (p : ℝ → ι → I → ℤ) (t D : ℝ) : Prop :=
  ∀ᶠ u in 𝓝 t, ∀ᶠ j in l, ∀ z : I → ℤ, (∀ i, z i ∈ Set.uIcc (p t j i) (p u j i)) →
    ∀ i k, |step (N j) (step (N j) (X j) i) k z| ≤ D

private theorem between {a b z : ℤ} (h : z ∈ Set.uIcc a b) :
    |(z:ℝ)-a| ≤ |(b:ℝ)-a| := by
  have hu : |z-a| ≤ |b-a| := by
    rcases le_total a b with hab | hba
    · rw [Set.uIcc_of_le hab,Set.mem_Icc] at h
      rw [abs_of_nonneg (sub_nonneg.mpr h.1),abs_of_nonneg (sub_nonneg.mpr hab)]
      omega
    rw [Set.uIcc_of_ge hba,Set.mem_Icc] at h
    rw [abs_of_nonpos (sub_nonpos.mpr h.2),abs_of_nonpos (sub_nonpos.mpr hba)]
    omega
  exact_mod_cast hu

theorem variation {f : (I → ℤ) → ℝ} {a b z : I → ℤ} {R : ℝ}
    (hr : 0 < R) (hd : 0 ≤ D)
    (h : ∀ y, (∀ i, y i ∈ Set.uIcc (a i) (b i)) → ∀ i, |step R f i y| ≤ D)
    (hz : ∀ i, z i ∈ Set.uIcc (a i) (b i)) :
    |f z - f a| ≤ ∑ i, |(b i:ℝ)/R - (a i:ℝ)/R| * D := by
  have hi : |f z - f a| ≤ ∑ i, |(z i:ℝ)-a i| * (D/R) := by
    apply box
    intro y hy i
    have hv := h y (fun k => Set.uIcc_subset_uIcc_left (hz k) (hy k)) i
    rw [step,abs_mul,abs_of_pos hr,mul_comm] at hv
    exact (le_div_iff₀ hr).mpr hv
  refine hi.trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← sub_div,abs_div,abs_of_pos hr,div_mul_eq_mul_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (between (hz i)) hd) hr.le

theorem Second.edges (hh : Second l N X p t D) (hd : 0 ≤ D)
    (hn : Tendsto N l atTop)
    (hp : ∀ᶠ u in 𝓝 t, ∀ i, Tendsto (fun j => (p u j i:ℝ)/N j)
      l (𝓝 (a i + (u-t)*v i)))
    (hw : ∀ i, Tendsto (fun j => step (N j) (X j) i (p t j)) l (𝓝 (w i))) :
    Edges l N X p t w := by
  intro ε hε
  let g (u : ℝ) := ∑ i, |a i + (u-t)*v i - a i| * D
  have hg : Continuous g := continuous_finsetSum _ fun _ _ =>
    ((continuous_const.add ((continuous_id.sub continuous_const).mul continuous_const)).sub
      continuous_const).abs.mul continuous_const
  have he : g t < ε/2 := by simpa [g] using half_pos hε
  have hp₀ : ∀ i, Tendsto (fun j => (p t j i:ℝ)/N j) l (𝓝 (a i)) := by
    simpa only [sub_self,zero_mul,add_zero] using hp.self_of_nhds
  filter_upwards [hh,hp,(hg.tendsto t).eventually_lt_const he] with u hu hpu he'
  have hs : Tendsto (fun j => ∑ i, |(p u j i:ℝ)/N j - (p t j i:ℝ)/N j| * D) l (𝓝 (g u)) :=
    tendsto_finsetSum _ fun i _ => ((hpu i).sub (hp₀ i)).abs.mul_const _
  filter_upwards [hu,hn.eventually (eventually_gt_atTop 0),hs.eventually_lt_const he',
    eventually_all.mpr fun i => Metric.tendsto_nhds.mp (hw i) _ (half_pos hε)]
    with j hj hj' hs' hv z hz i
  have ha := variation hj' hd (fun y hy k => hj y hy i k) hz
  have hb := hv i
  rw [Real.dist_eq] at hb
  exact (abs_sub_le _ (step (N j) (X j) i (p t j)) _).trans
    ((add_le_add (ha.trans hs'.le) hb.le).trans_eq (add_halves ε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Walk
end
