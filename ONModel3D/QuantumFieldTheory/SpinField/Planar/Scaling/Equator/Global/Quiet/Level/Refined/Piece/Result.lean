module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Piece.Whole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Dyadic.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Blend.Conditional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform polynomial price on the true small window. Only its
containing disk and the bound for preparations there remain in
the analytic estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Piece

open Set Metric Clearance
open scoped Topology Classical

variable {s R : ℝ} {i j : ℂ × ℝ} {K J L : Finset (ℂ × ℝ)} {n m : ℕ}
    {P : Finset ℂ} {p z : ℂ} {N S T : Set ℂ}

open UniqueCFT.Entropy.PulseWord.Algebra
open Read.Dyadic (Detects)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H} {Y : H →L[ℂ] H} {u C : ℝ}

open Blend (Growth)
open Filter

theorem containing (h : Dyadic.Small n s R N S T) (_hs : 0 < s) :
    ∃ p ∈ ball (0:ℂ) 6, ∀ z ∈ N ∪ S ∪ T, dist z p ≤ 40*s := by
  rcases (N ∪ S ∪ T).eq_empty_or_nonempty with he|⟨p,hp⟩
  · exact ⟨0,mem_ball_self (by norm_num),by simp [he]⟩
  exact ⟨p,h.inside hp,fun z hz => h.size z hz p hp⟩

theorem row (h : Dyadic.Small n s R N S T) (hp : ∀ z ∈ N ∪ S ∪ T, dist z p ≤ 40*s) :
    ∃ K, Family K s R n ∧ Row K p s N S T := by
  obtain ⟨K,k⟩ := h.circles
  have hb : Bornology.IsBounded (N ∪ S ∪ T) := isBounded_ball.subset h.inside
  refine ⟨K,⟨k.count,k.inner,fun i hi => (k.centers i hi).2,k.gap⟩,
    h.open₀,h.open₁,h.open₂,hb.subset ?_,hb.subset ?_,hb.subset subset_union_right,
    h.left,h.right,?_,?_,fun _ hz => hp _ (.inl (.inr hz)),h.far⟩
  · exact subset_union_left.trans subset_union_left
  · exact subset_union_right.trans subset_union_left
  · exact fun _ hz => k.covers (.inl (.inl hz))
  exact fun _ hz => k.covers (.inl (.inr hz))

def amount (A s : ℝ) := A * (1+|Real.log (s^12)|)^30

variable [TopologicalSpace.SeparableSpace H]

theorem growth (w : Seamless M) (h : Detects M Ω) (n : ℕ) (hR : 12 ≤ R) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ N S T, Dyadic.Small n s R N S T →
      ∀ p, (∀ z ∈ N ∪ S ∪ T, dist z p ≤ 40*s) →
      Growth (M (ball p (100*s))) Ω (M N) (M T) (M S) (amount A s) 30 := by
  obtain ⟨P,hP⟩ := cover
  obtain ⟨C,hC,hc⟩ := price h (n+P.card)
  refine ⟨(P.card:ℝ)*C,by positivity,?_⟩
  filter_upwards [fine (n+P.card) (show 1 ≤ R by linarith only [hR])] with s f N S T hs p hp
  obtain ⟨K,g,hk⟩ := row hs hp
  intro u hu Y hY he hy
  have hu' := zero_le_one.trans hu
  have hi := hk.whole w f.1 f.2 g hP (hc.test f.1.pos hu hY he hy) (by positivity) hy
  simpa only [charge,amount,mul_assoc] using hi

omit [TopologicalSpace.SeparableSpace H] in
theorem relation (w : Seamless M) (h : Dyadic.Small n s R N S T)
    (hp : ∀ z ∈ N ∪ S ∪ T, dist z p ≤ 40*s) (hs : 0 < s) (hx : ‖x‖ = 1) (hΩ : ‖Ω‖ = 1) :
    Form.Triple (M N) (M T) (M S) ∧ join (join (M N) (M T)) (M S) ≤ M (ball p (100*s)) ∧
    Section.charge M x Ω N S T = Blend.fee (M N) (M T) (M S) Ω x -
      Blend.fee (M N) (M T) (M S) Ω Ω := by
  obtain ⟨_,_,v⟩ := row h hp
  have hu := union w v.open₀ v.open₁ v.bounded₀ v.bounded₁
  have ht := union w v.open₀ v.open₂ v.bounded₀ v.bounded₂
  have hv : M (N ∪ S ∪ T) = join (join (M N) (M T)) (M S) := by
    rw [union_right_comm,union w (v.open₀.union v.open₂) v.open₁
      (v.bounded₀.union v.bounded₂) v.bounded₁,ht]
  refine ⟨⟨w.planar.matrix _ v.open₀ v.bounded₀,w.planar.matrix _ v.open₂ v.bounded₂,
    w.planar.matrix _ v.open₁ v.bounded₁,w.planar.locality v.disjoint₂,w.planar.locality v.disjoint₁,
    w.planar.locality (v.disjoint hs).symm⟩,?_,?_⟩
  · rw [← hv]
    exact w.planar.isotone fun _ hz => mem_ball.mpr (by linarith only [hp _ hz,hs])
  simp only [Section.charge,Blend.fee,Form.conditional,Form.information,
    Read.Mix.direction_unit hx,Read.Mix.direction_unit hΩ,hx,hΩ,one_pow,one_mul,hu,ht,hv,
    Blend.vacuum_reading _ hΩ]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Piece
