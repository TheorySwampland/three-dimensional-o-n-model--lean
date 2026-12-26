module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Window.Packet

/-! A packet is the density relative to the two centered complex
Gaussians and four driftless paths, times the original tilt and the
chosen extra terminal factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Window

open MeasureTheory Finset Four.Stream LeeYang Moderate
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate ENNReal

variable {N : ℕ+} {V E : Type} {m : ℕ} {β s Δ a B : ℝ}

variable (G : Graph N V E) (e : E)

def change (s : ℝ) (x : Sample m) (σ : V → Spin N) :=
  (∏ p, Fill.likelihood G.β (G.μ σ (e,p)) (x.1 p)) *
    ∏ i : Arm, Polar.tilt s (site G e σ i * conj (x.1 i.2)) (Polar.last (x.2 i))

def tilt (a : ℝ) (x : Sample m) (σ : V → Spin N) :=
  Endpoint.q a (first G e σ true) (x.1 true) (Polar.last (x.2 (true,true)))

theorem change_pos (s : ℝ) (x : Sample m) (σ : V → Spin N) :
    0 < change G e s x σ :=
  mul_pos (prod_pos fun _ _ => Fill.likelihood_pos G.pos _ _)
    (prod_pos fun _ _ => Polar.tilt_pos _ _ _)

theorem packet_zero (s : ℝ) (x : Sample m) (σ : V → Spin N) :
    packet G e s 0 1 x σ = (change G e s x σ : ℂ) := by
  rw [packet_one]
  simp only [change, Fintype.prod_prod_type, Fintype.prod_bool, phase, ite_true, Bool.false_eq_true,
    ite_false, plane_zero G.pos, site, Leaf.corner, Graph.μ, first, second, Complex.ofReal_mul]
  ring

theorem packet_tilt (s a : ℝ) (x : Sample m) (σ : V → Spin N) :
    packet G e s a 1 x σ = packet G e s 0 1 x σ * tilt G e a x σ := by
  simp only [packet_one, tilt, Fintype.prod_bool, phase, ite_true, Bool.false_eq_true, ite_false]
  rw [plane_tilt G.β s a]
  ring

theorem packet_eq (s a : ℝ) (L : Arm → ℝ) (x : Sample m) (σ : V → Spin N) :
    packet G e s a L x σ = (change G e s x σ : ℂ) * tilt G e a x σ * bump G e a L x σ := by
  rw [packet_bump, packet_tilt, packet_zero]

variable [Fintype E]

theorem boost_eq (t : E → ℝ) (z : Path N V E m) :
    G.boost t z = ∏ e, tilt G e (t e) (read e z) z.1.1 :=
  Endpoint.mark_edges G t z.1 _

theorem original_prod (t : E → ℝ) (σ : V → Spin N) :
    (∏ e, original G e (t e) σ) = Tilted.bias G t σ :=
  Tilted.product G t σ

omit [Fintype E] in
theorem extra_eq (t : E → ℝ) (L : Arm → ℝ) (z : Path N V E m) :
    extra G t e L z = bump G e (t e) L (read e z) z.1.1 := rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Window
end
