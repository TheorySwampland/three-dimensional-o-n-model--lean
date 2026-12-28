module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Disk
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! At each fixed past tip we first remove spatial smearing. Only after
subtracting the energy of the translated tip do we send the past tip to
infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Filter MeasureTheory Set UniqueCFT.Geometry.Cone
open scoped Topology Real

/-- At each fixed diameter u the actual axis reading lies below the
lower limit of the spatially smeared disk readings. -/
structure Smearing (L : ℝ → ℝ) (t E : ℝ) : Prop where
  nonneg : ∀ u, t ≤ u → 0 ≤ L u
  mono : MonotoneOn L (Ici t)
  approx : ∃ (F : ℕ → ℝ → ℝ) (e : ℕ → ℝ), (∀ n, Disk (F n) t (e n)) ∧
    Tendsto e atTop (𝓝 E) ∧ ∀ u, t < u → ∀ w < L u, ∀ᶠ n in atTop, w < F n u

variable {L : ℝ → ℝ} {E N Y t a : ℝ}

theorem Disk.smearing (h : Disk L t E) : Smearing L t E :=
  ⟨h.nonneg, h.mono, fun _ => L, fun _ => E, fun _ => h, tendsto_const_nhds,
    fun _ _ _ hw => Eventually.of_forall fun _ => hw⟩

theorem Smearing.positive (h : Smearing L t E) : 0 < t := by
  obtain ⟨_, _, hd, _⟩ := h.approx
  exact (hd 0).positive

theorem Smearing.bound (h : Smearing L t E) :
    AtMost (fun c => L (t / c)) (t * E / 2) := by
  obtain ⟨F, e, hd, he, hl⟩ := h.approx
  have ht := h.positive
  have hi (c : ℝ) (hc : c ∈ Ioo (0 : ℝ) 1) : t < t / c :=
    (lt_div_iff₀ hc.1).mpr (mul_lt_of_lt_one_right ht hc.2)
  exact AtMost.limit (F := fun n c => F n (t / c)) (fun n => (hd n).bound)
    ((he.const_mul t).div_const 2) (fun n c hc => (hd n).nonneg _ (hi c hc).le)
    (fun c hc => h.nonneg _ (hi c hc).le) (measurable_sample ht h.mono)
    (fun c hc => hl _ (hi c hc))

/-- The variable u is a+b. The energy coefficient is ab/(a+b). -/
def centered (L : ℝ → ℝ) (E N a Y c : ℝ) : ℝ :=
  let u := (a + Y) / c
  (L u - a * (u - a) * E / u) / N

/-- The exact remainder is quadratic in the future offset and inversely
proportional to the distance between the two finite tips. -/
theorem Smearing.centered_bound (h : Smearing L (a + Y) E) (hn : 0 < N) :
    AtMost (centered L E N a Y) (Y ^ 2 * E / (2 * (a + Y)) / N) := by
  have ht := h.positive
  let B := average fun c => L ((a + Y) / c)
  have hav : AverageAt L (a + Y) B := ⟨h.bound.1, rfl⟩
  have hd := hav.sub (average_affine ht (a * E) (-(a ^ 2 * E)))
  let g := fun c => L ((a + Y) / c) - (a * E + -(a ^ 2 * E) / ((a + Y) / c))
  have hg : AtMost (fun c => g c / N) ((B - (a * E + -(a ^ 2 * E) / (2 * (a + Y)))) / N) := by
    unfold AtMost average
    simp only [div_right_comm (g _) N]
    exact ⟨hd.1.div_const N, by rw [integral_div]; exact (congrArg (· / N) hd.2).le⟩
  refine hg.congr ?_ (div_le_div_of_nonneg_right ?_ hn.le)
  · intro c hc
    have hu := div_pos ht hc.1
    dsimp only [centered, g]
    generalize (a + Y) / c = u at hu ⊢
    field_simp
    ring
  · have hb : B ≤ (a + Y) * E / 2 := h.bound.2
    refine (sub_le_sub hb le_rfl).trans_eq ?_
    field_simp
    ring

def deviation (K : ℝ → ℝ → ℝ) (E N Y a : ℝ) :=
  centered (fun u => K a (u - a)) E N a Y

/-- The upper test applies to every sequence of admissible past tips,
even before a lower bound is available. -/
def UpperTest (d : ℝ → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ a in atTop, AtMost (d a) ε

theorem upper_test {K : ℝ → ℝ → ℝ} (hn : 0 < N)
    (h : ∀ᶠ a in atTop, Smearing (fun u => K a (u - a)) (a + Y) E) :
    UpperTest (deviation K E N Y) := by
  intro ε hε
  have he : Tendsto (fun a : ℝ => Y ^ 2 * E / (2 * (a + Y)) / N) atTop (𝓝 0) := by
    have ht : Tendsto (fun a : ℝ => 2 * (a + Y)) atTop atTop :=
      (tendsto_atTop_add_const_right atTop Y tendsto_id).const_mul_atTop (by norm_num)
    simpa only [zero_div] using (ht.const_div_atTop (Y ^ 2 * E)).div_const N
  filter_upwards [h, he.eventually_lt_const hε] with a ha hε'
  exact (ha.centered_bound hn).congr (fun _ _ => rfl) hε'.le

variable {d : ℝ → ℝ → ℝ}

theorem UpperTest.liminf (h : UpperTest d) {s : ℝ} {m : ℕ → ℝ}
    (hm : Tendsto m atTop atTop)
    (hb : IsBoundedUnder (· ≥ ·) atTop (fun j => average (d (Real.exp s * m j)))) :
    liminf (fun j => average (d (Real.exp s * m j))) atTop ≤ 0 := by
  refine le_of_forall_gt_imp_ge_of_dense fun ε hε =>
    liminf_le_of_frequently_le ?_ hb
  exact (((hm.const_mul_atTop (Real.exp_pos s)).eventually (h ε hε)).mono
    fun j hj => hj.2).frequently

/-- A lower trial estimate can be used without postulating convergence
of the normalized angular integral. -/
theorem UpperTest.compare (h : UpperTest d) {b : ℝ}
    (hl : ∀ z < b, ∃ᶠ a in atTop, z ≤ average (d a)) : b ≤ 0 := by
  by_contra! hb
  obtain ⟨u, hu, hu'⟩ := exists_between hb
  obtain ⟨v, hv, hv'⟩ := exists_between hu'
  obtain ⟨_, ha, ha'⟩ := ((hl v hv').and_eventually (h u hu)).exists
  exact hv.not_ge (ha.trans ha'.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end
