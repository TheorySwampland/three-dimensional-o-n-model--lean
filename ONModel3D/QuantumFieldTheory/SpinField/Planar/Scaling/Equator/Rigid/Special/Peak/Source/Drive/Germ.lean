module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.End
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! Describe moving fields by sequential local estimates. A
failed Hölder estimate at successively smaller radii would
produce two approaching points with an unbounded slope. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Drive

open Filter Set
open QFTInfra.Foundation (Point)
open scoped Topology

structure Germ (u : Ultrafilter ℕ) (f : ℕ → Point 2 → ℝ) (F : Point 2 → ℝ) : Prop where
  tracks : Cloud.tracks u f F
  slope : ∀ p : Point 2, ∀ y z : ℕ → Point 2, Tendsto y u (𝓝 p) → Tendsto z u (𝓝 p) →
    ∃ K ≥ (0:ℝ), ∀ᶠ i in u, |f i (y i) - f i (z i)| ≤ K * dist (y i) (z i)

variable {u : Ultrafilter ℕ} {f g : ℕ → Point 2 → ℝ} {F G : Point 2 → ℝ}

namespace Germ

theorem varies (h : Germ u f F) (hu : (u : Filter ℕ) ≤ atTop)
    {p : Point 2} {z : ℕ → Point 2} (hz : Tendsto z u (𝓝 p)) :
    Cloud.Varies u f z := by
  classical
  by_contra hn
  obtain ⟨r,_,hr,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  let bad (i n : ℕ) := ∃ x, dist x (z i) ≤ 34*r n ∧
    (n:ℝ) * dist x (z i) < |f i x - f i (z i)|
  have hb (n) : ∀ᶠ i in u, bad i n := by
    have hf : ¬∀ᶠ i in u, Cloud.Regular (f i) (z i) 1 n (r n) :=
      fun he => hn ⟨1,one_pos,n,Nat.cast_nonneg _,r n,hr _,he⟩
    filter_upwards [Ultrafilter.eventually_not.mpr hf] with i hi
    unfold Cloud.Regular at hi
    simp only [Real.rpow_one] at hi
    push Not at hi
    exact hi
  let k i := Nat.findGreatest (bad i) i
  have hk : Tendsto k u atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [(eventually_ge_atTop n).filter_mono hu,hb n] with i hi hj
    exact Nat.le_findGreatest hi hj
  let y i := if h' : bad i (k i) then h'.choose else p
  have hy : ∀ᶠ i in u, dist (y i) (z i) ≤ 34*r (k i) ∧
      (k i:ℝ) * dist (y i) (z i) < |f i (y i) - f i (z i)| := by
    filter_upwards [hb 0] with i hi
    have hj : bad i (k i) := Nat.findGreatest_spec (Nat.zero_le i) hi
    rw [show y i = hj.choose from dite_eq_left hj]
    exact hj.choose_spec
  have ht' := (ht.comp hk).const_mul 34
  rw [mul_zero] at ht'
  have hl : Tendsto y u (𝓝 p) := hz.congr_dist (by
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht'
    filter_upwards [hy] with i hi
    rw [dist_comm]
    exact hi.1)
  obtain ⟨K,_,hK⟩ := h.slope _ _ _ hl hz
  obtain ⟨i,hi,hj,he⟩ := (hy.and (hK.and
    ((tendsto_natCast_atTop_atTop.comp hk).eventually_ge_atTop K))).exists
  exact hi.2.not_ge (hj.trans (mul_le_mul_of_nonneg_right he dist_nonneg))

theorem const (u : Ultrafilter ℕ) (k : ℝ) :
    Germ u (fun _ _ => k) (fun _ => k) :=
  ⟨fun _ _ _ => tendsto_const_nhds,fun _ _ _ _ _ =>
    ⟨0,le_rfl,Eventually.of_forall fun _ => by simp⟩⟩

theorem mul (h : Germ u f F) (k : Germ u g G) : Germ u (f*g) (F*G) := by
  refine ⟨fun _ _ hx => (h.tracks _ _ hx).mul (k.tracks _ _ hx),?_⟩
  intro p y z hy hz
  obtain ⟨A,ha,hA⟩ := h.slope _ _ _ hy hz
  obtain ⟨B,hb,hB⟩ := k.slope _ _ _ hy hz
  refine ⟨(|F p|+1)*B + A*(|G p|+1),by positivity,?_⟩
  filter_upwards [hA,hB,(h.tracks _ _ hy).abs.eventually_le_const (lt_add_one _),
    (k.tracks _ _ hz).abs.eventually_le_const (lt_add_one _)] with i hi hj hf hg
  simp only [Pi.mul_apply]
  rw [show f i (y i)*g i (y i) - f i (z i)*g i (z i) =
      f i (y i)*(g i (y i)-g i (z i)) + (f i (y i)-f i (z i))*g i (z i) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,add_mul,mul_assoc,mul_right_comm A]
  exact add_le_add (mul_le_mul hf hj (abs_nonneg _) (by positivity))
    (mul_le_mul hi hg (abs_nonneg _) (mul_nonneg ha dist_nonneg))

theorem smul (h : Germ u f F) (k : ℝ) : Germ u (k • f) (k • F) :=
  (const u k).mul h

theorem neg (h : Germ u f F) : Germ u (-f) (-F) := by
  simpa only [neg_one_smul] using h.smul (-1)

end Germ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Drive
end
