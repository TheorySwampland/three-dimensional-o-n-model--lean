module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Crop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Trace.Narrow

/-! One extra exponential power covers the sum over all retained orders in the translation estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

open Filter Finset Real WordJet PowerSeries Critical Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open StatisticalMechanics (move)
open Actual.Lattice (Close Compatible)
open TreeJet (late)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {l L : Filter ℕ} {N T j : ℕ → ℕ}
    {U : ℤ → Reference.Expansion ℕ A X}

open Actual.Lattice (read w)
open Meet (window)
variable {S : Finset Site} {i : ℤ} {s k B d : ℕ} {x : X} {v : Site} {M : ℝ}

theorem power (j : ℕ) (h : M ≤ (d:ℝ)) :
    exp (-(j:ℝ))^d ≤ exp (-M*j) := by
  rw [← exp_natCast_mul,mul_neg,← neg_mul]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (Nat.cast_nonneg _))

theorem price (j k : ℕ) (hk : k ≤ j) (M : ℝ) :
    (∑ _ ∈ range (k+1), exp (-(j:ℝ))^(⌈M⌉₊+1)) ≤ exp (-M*j) := by
  have h₁ : ((k+1:ℕ):ℝ) ≤ exp j := by
    rw [Nat.cast_succ]
    exact (add_le_add (Nat.cast_le.mpr hk) le_rfl).trans (add_one_le_exp _)
  rw [sum_const,card_range,nsmul_eq_mul,pow_succ]
  refine (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans ?_
  rw [mul_left_comm,← exp_add,add_neg_cancel,exp_zero,mul_one]
  exact power j (Nat.le_ceil M)

theorem fit (B j : ℕ) :
    exp ((B:ℝ)*j) ≤ exp (((B+1:ℕ):ℝ)*(1+j:ℝ)) :=
  (Nat.le_ceil _).trans (Probe.fits B j)

variable [MeasurableSpace A]

theorem forward {K : Channel (width m) A}
    (hn : Trace.Narrow l N T)
    (hf : ∀ L ≤ l, ∀ j : ℕ → ℕ, Tendsto j L atTop → Track.Long L j T →
      Survey.Forward L (Probe.scale j) T K U) :
    Forward l N K U := by
  intro k B M
  let P (s d : ℕ) : Prop := ∀ x : X, ‖x‖ ≤ 1 →
    Survey.Advances K (U (-(d:ℤ))) (U (-(d:ℤ)+1)) s x k
      ⌈exp (B*(d:ℝ))⌉₊ (exp (-M*d))
  refine (TreeJet.later_iff (f := P)).mpr (Trace.uniform (P := P) ?_)
  intro L hl j hj ht
  have hu := hn.long hl hj ht
  filter_upwards [hu 1,hf L hl j hj hu k (B+1) (Nat.succ_pos _) ⌈M⌉₊]
    with s hs hh x hx d hd S hS f h
  have hv := hh (-(j s:ℤ)) (Track.window_bound (Nat.succ_pos B) (by omega))
    (by omega) (by omega) (by omega) x hx d hd
  rw [Probe.window_eq] at hv
  exact (hv S (hS.trans (Critical.Cut.box_subset (Nat.ceil_mono (fit B (j s))))) f h).trans
    (power _ (Nat.le_ceil M))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
