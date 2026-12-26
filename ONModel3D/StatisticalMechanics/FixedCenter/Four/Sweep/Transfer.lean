module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep.Leaf
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep.Earlier

/-! Transfer the squared prediction estimate to pendants. Already observed
sites may be paid separately, with zero expense for weights supported by
the entrance event. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep

open Filter MeasureTheory LeeYang PhaseDiagram Moderate Scan Precise
open scoped Topology
open Compare (leaf continuous_leaf)
open Moderate.Variance (Tame)

variable {N : ℕ+} {a b c : Fin N} {R k : ℕ} {β u s h v B : ℝ}
  {P : Plan (DyadicTorus k) R} {j : Fin R}
  {hab : a ≠ b} {w : Table (DyadicTorus k) R N} {f : Spin N → ℝ}

local notation "T" => DyadicTorus k
local notation "H" => dyadicAction β a b k s h

theorem transfer_extra (p : Pressure.Window β a b k u s h) (hP : P.Valid)
    (hw : Weight hab H P j w) (hf : Continuous f) (h1 : ∀ y, |f y| ≤ 1)
    (hpay : avg H P (fun i ω σ =>
      w i ω σ * deviation hab H P j Sum.inl (leaf a b 0 0 f) i ω σ ^ 2) ≤
        coefficient N * B * Real.sqrt (avg H P w))
    {E : Table T R N} (hE : ∀ i ω, Tame (E i ω)) (hE0 : ∀ i ω σ, 0 ≤ E i ω σ)
    (hr : ∀ i ω σ, Sum.inr i ∈ pre hab H P ω (P.atSite j i) σ →
      w i ω σ * deviation hab H P j Sum.inr f i ω σ ^ 2 ≤ E i ω σ) :
    avg H P (fun i ω σ => w i ω σ * deviation hab H P j Sum.inr f i ω σ ^ 2) ≤
      payment N s h B * Real.sqrt (avg H P w) + avg H P E := by
  have hH := Variance.continuous_dyadic β a b k s h
  let J := deviation hab H P j Sum.inl (leaf a b 0 0 f)
  have hJ : ∀ i ω, Tame (J i ω) :=
    tame_deviation hab H P j hH Sum.inl (continuous_leaf 0 0 hf)
  let G (i : T) (ω : Tape T R) (σ : Vertex T → Spin N) :=
    2 * (w i ω σ * J i ω σ ^ 2) + loss s h * w i ω σ
  have hG (i : T) (ω : Tape T R) : Tame (G i ω) :=
    ((tame_sq_weight hw hJ i ω).const_mul 2).add ((tame_weight hw i ω).const_mul _)
  refine le_trans (b := avg H P (fun i ω σ => G i ω σ + E i ω σ))
    (avg_mono_nonneg hH hP (fun i ω σ => mul_nonneg (hw.nonneg i ω σ) (sq_nonneg _))
      (fun i ω => (hG i ω).add (hE i ω)) ?_) ?_
  · intro i ω σ
    have h0 := hw.nonneg i ω σ
    by_cases hp : Sum.inr i ∈ pre hab H P ω (P.atSite j i) σ
    · exact (hr i ω σ hp).trans (le_add_of_nonneg_left
        (add_nonneg (by positivity) (mul_nonneg (loss_nonneg _ _) h0)))
    refine le_trans ?_ (le_add_of_nonneg_right (hE0 _ _ _))
    unfold G J
    linarith only [mul_le_mul_of_nonneg_left (pendant_sq hab p hf h1 P j hp) h0]
  · rw [avg_add P hH hG hE]
    apply add_le_add_left
    unfold G
    rw [avg_add P hH (fun i ω => (tame_sq_weight hw hJ i ω).const_mul 2)
      (fun i ω => (tame_weight hw i ω).const_mul _), avg_const_mul, avg_const_mul]
    have ht := mul_le_mul_of_nonneg_left (avg_le_root hw hH hP) (loss_nonneg s h)
    unfold payment J
    linarith only [ht, hpay]

theorem transfer_entry (p : Pressure.Window β a b k u s h) (hP : P.Valid)
    (hw : Weight hab H P j w) (he : w ≤ entrance hab H P j)
    (hf : Continuous f) (h1 : ∀ y, |f y| ≤ 1)
    (hpay : avg H P (fun i ω σ =>
      w i ω σ * deviation hab H P j Sum.inl (leaf a b 0 0 f) i ω σ ^ 2) ≤
        coefficient N * B * Real.sqrt (avg H P w)) :
    avg H P (fun i ω σ => w i ω σ * deviation hab H P j Sum.inr f i ω σ ^ 2) ≤
      payment N s h B * Real.sqrt (avg H P w) := by
  have hH := Variance.continuous_dyadic β a b k s h
  refine (transfer_extra (E := fun _ _ _ => 0) p hP hw hf h1 hpay
    (fun _ _ => Variance.tame_const 0) (fun _ _ _ => le_rfl) ?_).trans_eq
    (by rw [avg_const P hH, add_zero])
  intro i ω σ hr
  have hn : ¬enter hab H P ω σ (P.atSite j i) :=
    fun ha => unread hab H P j ha hr
  have h0 := he i ω σ
  rw [entrance, ite_eq_right hn] at h0
  exact mul_nonpos_of_nonpos_of_nonneg h0 (sq_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep
end
