module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep.Coordinate

/-! The weak-plane defect is bounded above by the projected observable
and twice the squared prediction of the outer coordinate. The difference
is half the nonnegative posterior strong-plane harmonic. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep

open Filter MeasureTheory LeeYang PhaseDiagram Moderate Scan Precise
open scoped Topology
open Compare (continuous_coordinate)

variable {N : ℕ+} {a b c : Fin N} {R k : ℕ} {β u s h v B : ℝ}
  {P : Plan (DyadicTorus k) R} {j : Fin R}
  {hab : a ≠ b} {w : Table (DyadicTorus k) R N} {f : Spin N → ℝ}

local notation "T" => DyadicTorus k
local notation "H" => dyadicAction β a b k s h

def gap (b c : Fin N) (y : Spin N) : ℝ := y.val b ^ 2 - y.val c ^ 2

theorem continuous_gap (b c : Fin N) : Continuous (gap b c) :=
  ((continuous_coordinate b).pow 2).sub ((continuous_coordinate c).pow 2)

def bias (β : ℝ) (a b c : Fin N) (k : ℕ) (s h : ℝ) :=
  mean (dyadicAction β a b k s h) (fun τ => gap b c (τ (.inr 0)))

theorem mean_radial (c : Fin N) (i : T) :
    mean H (fun τ => radial a b c (τ (.inr i))) = 1 / 2 * Pressure.second β a b k s h +
      bias β a b c k s h := by
  refine (Compare.mean_pendant_site β (dyadicProjection k) s h a b i (radial a b c)).trans ?_
  have hH := Variance.continuous_dyadic β a b k s h
  have hf (d e : Fin N) : Continuous (fun τ : Vertex T → Spin N => gap d e (τ (.inr 0))) :=
    (continuous_gap d e).comp (continuous_apply _)
  refine (LayerBridge.Capacity.mean_add _ ((hf a b).const_mul (1 / 2)) (hf b c) hH).trans ?_
  rw [LayerBridge.Capacity.mean_const_mul]
  rfl

theorem predicted_radial (hab : a ≠ b) (P : Plan T R) (j : Fin R) (c : Fin N)
    (i : T) (ω : Tape T R) (σ : Vertex T → Spin N) :
    prediction hab H P j Sum.inr (radial a b c) i ω σ =
      1 / 2 * Stage.A hab H P j i ω σ +
        prediction hab H P j Sum.inr (gap b c) i ω σ := by
  have hH := Variance.continuous_dyadic β a b k s h
  have hf (d e : Fin N) : Continuous (fun τ : Vertex T → Spin N => gap d e (τ (.inr i))) :=
    (continuous_gap d e).comp (continuous_apply _)
  have hf' : Continuous (fun τ : Vertex T → Spin N => 1 / 2 * gap a b (τ (.inr i))) :=
    (hf a b).const_mul _
  refine (Record.look_add (S := pre hab H P ω (P.atSite j i) σ) hab hH hf' (hf b c) σ).trans ?_
  rw [Record.look_const_mul]
  rfl

private theorem square_three {x a b c : ℝ} (hx : 0 ≤ x) (hc : c ^ 2 ≤ 1)
    (he : x ≤ a + b + 2 * c ^ 2) :
    x ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 12 * c ^ 2 := by
  have ht := pow_le_pow_left₀ hx he 2
  have hu := mul_le_mul_of_nonneg_left hc (sq_nonneg c)
  linarith only [ht, hu, sq_nonneg (a - b), sq_nonneg (a - 2 * c ^ 2), sq_nonneg (b - 2 * c ^ 2)]

theorem defect_sq (hβ : 0 < β) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (p : Pressure.Window β a b k u s h) (hg : bias β a b c k s h ≤ u ^ 5)
    (P : Plan T R) (j : Fin R) (i : T) (ω : Tape T R) (σ : Vertex T → Spin N) :
    z hab H P j c i ω σ ^ 2 ≤
      3 * deviation hab H P j Sum.inr (radial a b c) i ω σ ^ 2 + 12 * u ^ 8 +
      12 * prediction hab H P j Sum.inr (fun y => y.val c) i ω σ ^ 2 := by
  obtain ⟨hX, _, hA, hZ⟩ := Scan.bounds hβ hab hca.symm hcb.symm p P j i ω σ
  have h0 : 0 ≤ Stage.A hab H P j i ω σ := (pow_nonneg hX 4).trans hA
  rw [show 12 * u ^ 8 = 3 * (2 * u ^ 4) ^ 2 by ring]
  refine square_three hZ (prediction_sq_le hab β s h P j c i ω σ) ?_
  rw [deviation, predicted_radial, mean_radial]
  have h1 : u ^ 5 ≤ u ^ 4 := pow_le_pow_of_le_one p.pos.le p.small (by decide)
  change prediction hab H P j Sum.inr (gap b c) i ω σ +
    2 * prediction hab H P j Sum.inr (fun y => y.val c) i ω σ ^ 2 ≤ _
  linarith only [h0, h1, hg, p.bound]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep
end
