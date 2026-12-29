module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Pass
public import UniqueCFT.Entropy.Loop.Quadrant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two separated quarter sweeps in the pole have an ordinary
physical limit at each regular ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical

open Set Real Metric Filter UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry (angleWidth)
open scoped Topology

def north := arc 0 (4*angleWidth)

def south := arc (8*angleWidth) (12*angleWidth)

variable {κ R t : ℝ}

private theorem north_region (hd : 0 < R+t) :
    ArcLoop.region (R+t) t 0 (4*angleWidth) = loopQuarter R t 1 := by
  rw [ArcLoop.region, ArcLoop.path₀ hd, loopQuarter]

private theorem south_region (hd : 0 < R+t) :
    ArcLoop.region (R+t) t (8*angleWidth) (12*angleWidth) = loopQuarter R t (-1) := by
  rw [ArcLoop.region, ArcLoop.path₂ hd, loopQuarter]

private theorem quarter_disjoint (hκ : κ ∈ Ioo (1:ℝ) 2) :
    Disjoint (closure (north κ)) (closure (south κ)) := by
  let t := thickness κ
  have hp : 2 < κ+1 := by linarith only [hκ.1]
  have ht : t < 1/2 := one_div_lt_one_div_of_lt two_pos hp
  have he : (1-t)+t = 1 := sub_add_cancel 1 t
  have hd : 0 < (1-t)+t := by rw [he]; exact zero_lt_one
  have hle : t ≤ 2*(1-t) := by linarith only [ht]
  have hn : north κ = loopQuarter (1-t) t 1 := by
    simpa only [north, arc, he] using north_region hd
  have hs : south κ = loopQuarter (1-t) t (-1) := by
    simpa only [south, arc, he] using south_region hd
  rw [hn, hs]
  have hi := closure_minimal ((LoopQuarter.inside hd hle).trans ball_subset_closedBall)
    isClosed_closedBall
  have ho := closure_minimal
    (subset_compl_iff_disjoint_right.mpr (LoopQuarter.outside hd hle))
    isOpen_ball.isClosed_compl
  refine disjoint_left.mpr fun z hz hw => ho hw ?_
  exact closedBall_subset_ball (by linarith only [hd]) (hi hz)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {S : Finset Sweep.Site → ℝ} {r : ℕ → ℝ}

theorem quarter (q : Regular Ω M north south κ) (hκ : κ ∈ Ioo (1:ℝ) 2)
    (h : Curve.PairTransfer S (fun i => (κ+1)*r i) Ω M) (hr : ∀ i, 0 < r i)
    (hs : Submodular S) :
    Tendsto (fun i => mutualCost S (loopQuarter (κ*r i) (r i) 1)
      (loopQuarter (κ*r i) (r i) (-1))) atTop
      (𝓝 (mutualInfo Ω (M (north κ)) (M (south κ)))) := by
  let N (i : ℕ) := (κ+1)*r i
  have hp : 0 < κ+1 := add_pos (zero_lt_one.trans hκ.1) zero_lt_one
  have hN (i : ℕ) : 0 < N i := mul_pos hp (hr i)
  have hL (i : ℕ) : N i = κ*r i+r i := by dsimp only [N]; ring
  have hunit : (κ+1)*thickness κ = 1 := by rw [thickness, mul_one_div, div_self hp.ne']
  have hR (i : ℕ) : N i*thickness κ = r i := calc
    N i*thickness κ = (κ+1)*thickness κ*r i := by dsimp only [N]; ring
    _ = r i := by rw [hunit, one_mul]
  have scale₁ (i : ℕ) : magnify (N i) (north κ) = loopQuarter (κ*r i) (r i) 1 := by
    rw [north, arc, arc_scale (hN i), mul_one, hR, hL]
    exact north_region ((hL i) ▸ hN i)
  have scale₂ (i : ℕ) : magnify (N i) (south κ) = loopQuarter (κ*r i) (r i) (-1) := by
    rw [south, arc, arc_scale (hN i), mul_one, hR, hL]
    exact south_region ((hL i) ▸ hN i)
  have ha : Nested north := arc_nested ..
  have hb : Nested south := arc_nested ..
  have hl := pair_limit (N := N) h hN hs ha hb ⟨hκ,quarter_disjoint hκ⟩ q
    (ha.window hκ) (hb.window hκ) Subset.rfl Subset.rfl subset_closure subset_closure
  simpa only [scale₁, scale₂] using hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical
end
