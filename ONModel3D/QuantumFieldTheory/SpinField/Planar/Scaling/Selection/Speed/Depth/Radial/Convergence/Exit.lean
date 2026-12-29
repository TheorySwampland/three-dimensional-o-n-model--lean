module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Exit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Length
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Group.Basic

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Convergence

open Asymptotics Filter
open scoped Topology

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    {Y : ℕ → X} {Q : X} {Z : ℕ → E} {z : E}
    {u w ε H : ℕ → ℝ} {δ c C : ℝ}

/-- Cap the cost outside the region where the control is used. -/
theorem local_short (hu : ∀ n, 0 ≤ u n) (ht : Tendsto u atTop (𝓝 0))
    (hw : ∀ n, 0 ≤ w n) (hε : ∀ n, 0 ≤ ε n)
    (hc : 0 < c) (hC : 0 < C) (hδ : 0 < δ) (hs : Summable (fun n => ε n ^ δ))
    {K : ℝ} (hK : 0 < K) :
    Short w (fun n => w n ≤ K*u n ∧ Control w ε H c C δ n) := by
  let r (n : ℕ) := min (w n) (K*u n)
  have hr : ∀ n, 0 ≤ r n := fun n => le_min (hw n) (mul_nonneg hK.le (hu n))
  have hrt : Tendsto r atTop (𝓝 0) := by
    have h := ht.const_mul K
    rw [mul_zero] at h
    exact squeeze_zero hr (fun _ => min_le_right _ _) h
  have h : Short r (fun n => w n ≤ K*u n ∧ Control w ε H c C δ n) := by
    refine short_of_control (H := H) hr hε hrt hc hC hδ hs ?_
    refine Eventually.of_forall fun n hn => ?_
    unfold Control r
    rw [min_eq_left hn.1]
    exact hn.2
  intro a b ha hab hg
  refine (h a b ha hab hg).congr' ?_
  filter_upwards [hg] with n hn
  exact Finset.sum_congr rfl fun j hj => min_eq_left (hn j hj).1

/-- The norm of the record controls all its components across the
last step. Each one can have its own Lipschitz constant. -/
theorem endpoint {a b : ℕ → ℕ} {g : ℕ → Prop}
    (h : Short w g) (ha : Tendsto a atTop atTop)
    (hab : ∀ᶠ n in atTop, a n < b n)
    (hg : ∀ᶠ n in atTop, ∀ j ∈ Finset.Ico (a n) (b n), g j)
    (hz : Tendsto (Z ∘ a) atTop (𝓝 z))
    {L : ℝ} (hl : ∀ᶠ n in atTop, ∀ j ∈ Finset.Ico (a n) (b n),
      ‖Z (j+1) - Z j‖ ≤ L * w j) :
    Tendsto (Z ∘ b) atTop (𝓝 z) := by
  have ht := (h a b ha hab hg).const_mul L
  rw [mul_zero] at ht
  apply hz.congr_dist
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [hab, hl] with n hn he
  rw [Finset.mul_sum]
  refine dist_le_Ico_sum_of_dist_le (f := Z) hn.le ?_
  intro j hj hj'
  rw [dist_comm,dist_eq_norm]
  exact he _ (Finset.mem_Ico.mpr ⟨hj,hj'⟩)

/-- The coarse clock controls the endpoint costs. Inside the path
only the finer, measured cost is charged. -/
theorem exit
    (hu : ∀ n, 0 ≤ u n) (ht : Tendsto u atTop (𝓝 0))
    (hw : ∀ n, 0 ≤ w n) (hε : ∀ n, 0 ≤ ε n)
    (hc : 0 < c) (hC : 0 < C) (hδ : 0 < δ) (hs : Summable (fun n => ε n ^ δ))
    (hstart : ∃ a : ℕ → ℕ, Tendsto a atTop atTop ∧ Tendsto (Y ∘ a) atTop (𝓝 Q))
    (hread : Tendsto Z (atTop ⊓ comap Y (𝓝 Q)) (𝓝 z))
    (hident : ∀ b : ℕ → ℕ, Tendsto b atTop atTop →
      Tendsto (Z ∘ b) atTop (𝓝 z) → Tendsto (Y ∘ b) atTop (𝓝 Q))
    (hupper : w =O[atTop ⊓ comap Y (𝓝 Q)] u)
    (hjump : (fun n => Z (n+1) - Z n) =O[atTop ⊓ comap Y (𝓝 Q)] w)
    (hcontrol : ∀ᶠ n in (atTop ⊓ comap Y (𝓝 Q)), Control w ε H c C δ n) :
    Tendsto Y atTop (𝓝 Q) := by
  classical
  obtain ⟨K,hK,hupp⟩ := hupper.exists_pos
  obtain ⟨L,_,hstep⟩ := hjump.exists_pos
  have he : ∀ᶠ n in (atTop ⊓ comap Y (𝓝 Q)), (w n ≤ K*u n ∧ Control w ε H c C δ n) ∧
      ‖Z (n+1) - Z n‖ ≤ L*w n := by
    filter_upwards [hupp.bound,hstep.bound,hcontrol] with n hn hr hc'
    rw [Real.norm_of_nonneg (hw _),Real.norm_of_nonneg (hu _)] at hn
    rw [Real.norm_of_nonneg (hw _)] at hr
    exact ⟨⟨hn,hc'⟩,hr⟩

  obtain ⟨s,hs',t,ht',hst⟩ := eventually_inf.mp he
  obtain ⟨V,hV,hsub⟩ := mem_comap.mp ht'
  obtain ⟨a,ha,haY⟩ := hstart
  have ha' : Tendsto a atTop (atTop ⊓ comap Y (𝓝 Q)) :=
    tendsto_inf.mpr ⟨ha,tendsto_comap_iff.mpr haY⟩
  by_contra hy
  obtain ⟨U,hU,hout⟩ := not_tendsto_iff_exists_frequently_notMem.mp hy
  have hex (n : ℕ) : ∃ j, a n ≤ j ∧ Y j ∉ V ∩ U := by
    obtain ⟨j,hj,h⟩ := frequently_atTop.mp hout (a n)
    exact ⟨j,hj,fun hj' => h hj'.2⟩
  let b (n : ℕ) := Nat.find (hex n)
  have hb (n : ℕ) : a n ≤ b n ∧ Y (b n) ∉ V ∩ U := Nat.find_spec (hex n)
  have hab : ∀ᶠ n in atTop, a n < b n := by
    filter_upwards [haY.eventually_mem (inter_mem hV hU)] with n hn
    exact (hb n).1.lt_of_ne fun h => (hb n).2 (h ▸ (show Y (a n) ∈ V ∩ U from hn))
  obtain ⟨N,hN⟩ := mem_atTop_sets.mp hs'
  have hseg : ∀ᶠ n in atTop, ∀ j ∈ Finset.Ico (a n) (b n),
      (w j ≤ K*u j ∧ Control w ε H c C δ j) ∧ ‖Z (j+1) - Z j‖ ≤ L*w j := by
    filter_upwards [ha.eventually_ge_atTop N] with n hn j hj
    obtain ⟨hj,hj'⟩ := Finset.mem_Ico.mp hj
    have hm : Y j ∈ V ∩ U := by
      exact Classical.byContradiction fun h => Nat.find_min (hex n) hj' ⟨hj,h⟩
    exact hst j ⟨hN j (hn.trans hj),hsub hm.1⟩
  have hlast := endpoint (local_short hu ht hw hε hc hC hδ hs hK) ha hab
    (hseg.mono fun _ hn j hj => (hn j hj).1) (hread.comp ha')
    (L := L) (hseg.mono fun _ hn j hj => (hn j hj).2)
  have hy' := hident b (tendsto_atTop_mono (fun n => (hb n).1) ha) hlast
  obtain ⟨n,hn⟩ := (hy'.eventually_mem (inter_mem hV hU)).exists
  exact (hb n).2 hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Convergence
end
