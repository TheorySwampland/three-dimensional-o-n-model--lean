module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Cross.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Statement
import Mathlib.Tactic.Ring

/-! Contract the three marked Ward variations with a fixed
vector. Estimate the rounding error before the spatial integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Insertion
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Cross

variable {F : Frame} {A : Observable} {u : ℝ}

open Equator.Quiet.Profile.Transport.Ward (marked special variation)
open Source.Lattice (Window)

variable {w : Window} {B D E M ε : ℝ} {W ω a : Point 2 → ℝ}

def totalMark (F : Frame) (w : Window) (b : Point 2) (W ω a : Point 2 → ℝ) (r : ℝ) :=
  let L := ω + r • a
  ∑ i, b i * marked F w.u i (F.source W L) L

def moment (F : Frame) (w : Window) (b : Point 2) (W ω a : Point 2 → ℝ) (r : ℝ) :=
  let L := ω + r • a
  2 * (b ⬝ᵥ (fun i => F.moment w.u w.v w.a w.L (F.source W L) L i))

theorem marked_identity (F : Frame) (w : Window) (b : Point 2) (W ω a : Point 2 → ℝ)
    (r : ℝ) :
    totalMark F w b W ω a r = moment F w b W ω a r +
      ∑ i, b i * Variation.marked F w W ω a i r := by
  simp only [totalMark,moment,Variation.marked,dotProduct,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem contracted (h : Variation.Estimate F w B D E M ε)
    (hd : Variation.Data F B D E M W ω a) {b : Point 2} {v : ℝ}
    (hm : HasDerivAt (moment F w b W ω a) v 0) :
    ∃ e, HasDerivAt (totalMark F w b W ω a) (v+e) 0 ∧
      |e| ≤ (∑ i, |b i|) * ε := by
  choose e he hc using h.center W ω a hd
  refine ⟨∑ i, b i * e i,?_,?_⟩
  · rw [show totalMark F w b W ω a =
        (fun r => moment F w b W ω a r + ∑ i, b i * Variation.marked F w W ω a i r) from
      funext fun r => marked_identity ..]
    exact hm.add (HasDerivAt.fun_sum fun i _ => (he i).const_mul _)
  rw [Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hc i) (abs_nonneg _))

theorem split_mark {f h : Point 2 → ℝ} (p : Prepared F w.u A f)
    {b : Point 2} {r : ℝ} {d : Point 2 → ℝ} (hf : f = F.source W (ω + r • a))
    (ha : center F w.u A f = F.insert w.u 0 f (ω+r • a))
    (hd : Integrable d) (hi : Integrable h) (hz : ∀ x, h x * cut w.u x = 0)
    (he : ∀ i, Integrable (Equator.Quiet.Profile.Transport.Ward.variation F (special i) f (ω+r • a)))
    (hv : ∀ x, d x = (∑ i, b i * Equator.Quiet.Profile.Transport.Ward.variation F (special i) f (ω+r • a) x) + h x) :
    first F w.u A f d = totalMark F w b W ω a r + cov F f (center F w.u A f) (F.field h) := by
  rw [p.linear hd he hi hv,p.away hi hz]
  congr 1
  unfold totalMark
  dsimp only
  rw [← hf]
  exact Finset.sum_congr rfl fun i _ => by rw [first,ha]; rfl

end Cross

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
