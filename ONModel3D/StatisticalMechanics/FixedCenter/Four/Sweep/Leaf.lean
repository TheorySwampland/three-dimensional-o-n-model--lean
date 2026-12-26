module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep.Base

/-! For an unread pendant the conditional signal is close to the lattice
response at zero field. Centering costs the same error a second time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep

open Filter MeasureTheory LeeYang PhaseDiagram Moderate Scan Precise
open scoped Topology
open Compare (leaf continuous_leaf)

variable {N : ℕ+} {a b c : Fin N} {R k : ℕ} {β u s h v B : ℝ}
  {P : Plan (DyadicTorus k) R} {j : Fin R}
  {hab : a ≠ b} {w : Table (DyadicTorus k) R N} {f : Spin N → ℝ}

local notation "T" => DyadicTorus k
local notation "H" => dyadicAction β a b k s h

def loss (s h : ℝ) := 32 * Real.exp 4 ^ 2 * (h + s) ^ 2

def payment (N : ℕ+) (s h B : ℝ) := 2 * coefficient N * B + loss s h

theorem loss_nonneg (s h : ℝ) : 0 ≤ loss s h := by unfold loss; positivity

theorem payment_nonneg (N : ℕ+) (s h : ℝ) (hB : 0 ≤ B) : 0 ≤ payment N s h B :=
  add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (coefficient_nonneg _)) hB) (loss_nonneg _ _)

theorem look_leaf_le (hab : a ≠ b) (p : Pressure.Window β a b k u s h)
    (hf : Continuous f) (h1 : ∀ y, |f y| ≤ 1)
    {S : Finset (Vertex T)} {i : T} (hn : Sum.inr i ∉ S) (σ : Vertex T → Spin N) :
    |look hab H (fun τ => f (τ (.inr i))) S σ -
      look hab H (fun τ => leaf a b 0 0 f (τ (.inl i))) S σ| ≤ 2 * Real.exp 4 * (h + s) := by
  have hH := Variance.continuous_dyadic β a b k s h
  let L (s h : ℝ) (τ : Vertex T → Spin N) := leaf a b s h f (τ (.inl i))
  have hc (s h : ℝ) : Continuous (L s h) := (continuous_leaf s h hf).comp (continuous_apply _)
  have hl := Compare.look_leaf (β := β) (p := dyadicProjection k) (s := s) (h := h) hf
    (G := fun _ => 1) continuous_const (fun _ _ => rfl) hab hn σ
  simp only [one_mul] at hl
  have hl' : look hab H (fun τ => f (τ (.inr i))) S σ = look hab H (L s h) S σ := hl
  have he := Record.look_add (S := S) hab hH ((hc s h).sub (hc 0 0)) (hc 0 0) σ
  simp only [Pi.sub_apply, sub_add_cancel] at he
  rw [hl', he, add_sub_cancel_right]
  exact Record.abs_look_le hab hH ((hc s h).sub (hc 0 0)) (fun τ =>
    Compare.abs_leaf_sub_le hab p.plane p.sle p.hpos.le p.upper hf h1 _) σ

private theorem center_sq {a b c d s h : ℝ}
    (ha : |a - b| ≤ 2 * Real.exp 4 * (h + s))
    (hc : |c - d| ≤ 2 * Real.exp 4 * (h + s)) :
    (a - c) ^ 2 ≤ 2 * (b - d) ^ 2 + loss s h := by
  have h1 : |(a - c) - (b - d)| ≤ 4 * Real.exp 4 * (h + s) := by
    obtain ⟨h1, h2⟩ := abs_le.mp ha
    obtain ⟨h3, h4⟩ := abs_le.mp hc
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 := sq_le_sq.mpr (h1.trans (le_abs_self _))
  unfold loss
  linarith only [h2, sq_nonneg ((a - c) - 2 * (b - d))]

theorem pendant_sq (hab : a ≠ b) (p : Pressure.Window β a b k u s h)
    (hf : Continuous f) (h1 : ∀ y, |f y| ≤ 1) (P : Plan T R) (j : Fin R)
    {i : T} {ω : Tape T R} {σ : Vertex T → Spin N}
    (hn : Sum.inr i ∉ pre hab H P ω (P.atSite j i) σ) :
    deviation hab H P j Sum.inr f i ω σ ^ 2 ≤
      2 * deviation hab H P j Sum.inl (leaf a b 0 0 f) i ω σ ^ 2 + loss s h := by
  have hH := Variance.continuous_dyadic β a b k s h
  have h0 := look_leaf_le hab p hf h1 (i := i) (Finset.notMem_empty _) σ
  rw [Variance.look_empty (F := fun τ => f (τ (.inr i))) hab hH (hf.comp (continuous_apply _)),
    Variance.look_empty (F := fun τ => leaf a b 0 0 f (τ (.inl i))) hab hH
      ((continuous_leaf 0 0 hf).comp (continuous_apply _))] at h0
  exact center_sq (look_leaf_le hab p hf h1 hn σ) h0

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep
end
