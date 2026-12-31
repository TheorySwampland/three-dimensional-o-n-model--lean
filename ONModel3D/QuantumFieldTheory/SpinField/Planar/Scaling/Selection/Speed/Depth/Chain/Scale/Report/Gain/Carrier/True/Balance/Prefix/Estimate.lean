module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Prefix.Barrier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Dual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Moment control of covariance and localization under changes
of the reported alphabet across a panel. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory StatisticalMechanics NonGaussian
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open Meet.Reading (project)
open UniqueCFT.Report (Law)
open Ladder (Level Table)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {X A : Type} [Fintype X] {m n N L : ℕ} {b : Site → X → A}
    {D : Sensor X 0 L} {ν : ProbabilityMeasure Ω}

variable {p : Law (Word X N)} {h : box n ⊆ box N} {ε M B ρ : ℝ} {F H : Word X N → ℝ}
    {k : ℕ}

omit [Fintype X] in
theorem sees_localChart (b : Site → X → A) (h : box n ⊆ box N) :
    Sees (chart b) (localChart b h) :=
  fun _ _ he => congrArg (project h) he

theorem Barrier.cov_mean (hs : Barrier p b m h ε) (hM : 0 < M) (hf : ∀ x, |F x| ≤ M)
    (hF : ReadsOn (fun i : ↥(box N) => i.val ∈ box m) F)
    (hB : 0 < B) (hb : ∀ x, |H x| ≤ B) (hH : Edge b n H) :
    p.mean (fun x => |cov p (chart b) F H x|) ≤ M*(2*B)*ε := by
  obtain ⟨g,hs',hg⟩ := hs.scale hM hf hF
  have ha : Sees (chart b) g := (sees_localChart b h).trans hs'
  rw [cov_offset p (chart b) F H ha]
  refine dual_mean _ _ _ fun w hw hw' => ?_
  simp only [mul_assoc (_ - _) (_ - _) (w _)]
  refine hg (fun x => (H x - expect p (chart b) H x) * w x) (by positivity : 0 < 2*B) (fun x => ?_) (fun x y he ho => ?_)
  · rw [abs_mul]
    exact (mul_le_mul (centered_bound _ _ hb x) (hw' x) (abs_nonneg _) (by positivity)).trans_eq
      (mul_one _)
  dsimp only
  rw [hH x y he ho,sees_expect p (chart b) H he,hw he]

theorem Barrier.cov (hs : Barrier p b m h ε) (hk : 0 < k) (hρ : 0 ≤ ρ) (hε : ε ≤ ρ^k)
    (hM : 0 < M) (hf : ∀ x, |F x| ≤ M) (hF : ReadsOn (fun i : ↥(box N) => i.val ∈ box m) F)
    (hB : 0 < B) (hb : ∀ x, |H x| ≤ B) (hH : Edge b n H) :
    Moment p k (M*(2*B)*ρ) (Balance.cov p (chart b) F H) := by
  exact Moment.of_scaled hk (by positivity) hρ (cov_bound _ _ hM.le hf hb)
    ((hs.cov_mean hM hf hF hB hb hH).trans (mul_le_mul_of_nonneg_left hε (by positivity)))

variable {Y : Type} {u : Word X N → Y}

theorem Barrier.localize_mean (hs : Barrier p b m h ε) (hM : 0 < M) (hf : ∀ x, |F x| ≤ M)
    (hF : ReadsOn (fun i : ↥(box N) => i.val ∈ box m) F)
    (ht : Sees (chart b) u) (hi : Sees u (localChart b h)) :
    p.mean (fun x => |expect p (chart b) F x - expect p u F x|) ≤ 2*M*ε := by
  obtain ⟨g,hs',hg⟩ := hs.scale hM hf hF
  let a := g
  have ha : Sees (localChart b h) a := hs'
  have hu := sees_localChart b h
  have he {I : Type} (u : Word X N → I) (hu : Sees (chart b) u) (ha : Sees u a) :
      p.mean (fun x => |expect p u F x - a x|) ≤ M*ε := by
    have he (x) : expect p u F x - a x = expect p u (fun y => F y - a y) x :=
      congrFun (expect_offset p u F ha).symm x
    simp only [he]
    refine dual_mean _ _ _ fun w hw hw' => ?_
    simpa only [mul_one] using hg w zero_lt_one hw' (fun _ _ e _ => hw (hu e))
  calc
    _ ≤ p.mean (fun x => |expect p (chart b) F x - a x| +
        |expect p u F x - a x|) := by
      refine p.mean_mono fun x => ?_
      simpa only [sub_sub_sub_cancel_right] using
        abs_sub (expect p (chart b) F x - a x) (expect p u F x - a x)
    _ ≤ M*ε + M*ε := by
      rw [p.mean_add]
      exact add_le_add (he _ (fun _ _ e => e) (hu.trans ha)) (he _ ht (hi.trans ha))
    _ = _ := by ring

theorem Barrier.localize (hs : Barrier p b m h ε) (hk : 0 < k) (hρ : 0 ≤ ρ) (hε : ε ≤ ρ^k)
    (hM : 0 < M) (hf : ∀ x, |F x| ≤ M) (hF : ReadsOn (fun i : ↥(box N) => i.val ∈ box m) F)
    (ht : Sees (chart b) u) (hi : Sees u (localChart b h)) :
    Moment p k (2*M*ρ) (fun x => expect p (chart b) F x - expect p u F x) := by
  refine Moment.of_scaled hk (by positivity) hρ ?_
    ((hs.localize_mean hM hf hF ht hi).trans (mul_le_mul_of_nonneg_left hε (by positivity)))
  intro x
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (expect_bound _ _ hf x) (expect_bound _ _ hf x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
