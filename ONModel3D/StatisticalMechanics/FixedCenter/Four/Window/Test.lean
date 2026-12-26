module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Window.Pack

/-! Pulling the tilted test to the free array yields one factor per edge,
with the changed couplings and test attached only to the specified edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Window

open MeasureTheory Finset Four.Stream LeeYang Moderate
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate ENNReal

variable {N : ℕ+} {V E : Type} {m : ℕ} {β s Δ a B : ℝ}

variable (G : Graph N V E) (e : E)
variable (t : E → ℝ) (L : Arm → ℝ) (H : Sample m → ℝ)

def tagged (s : ℝ) (σ : V → Spin N) (x : Sample m) :=
  packet G e s (t e) L x σ * (H x : ℂ)

variable [Fintype E]

def test (z : Path N V E m) := weight G t e L z * (H (read e z) : ℂ)

theorem measurable_test [Fintype V] {H : Sample m → ℝ} (hH : Measurable H) :
    Measurable (test G e t L H) :=
  (continuous_weight G e t L m).measurable.mul
    (Complex.continuous_ofReal.measurable.comp (hH.comp (continuous_read e m).measurable))

variable [DecidableEq E]

def unrolled (s : ℝ) (σ : V → Spin N) (f : E) (x : Sample m) :=
  if f = e then tagged G e t L H s σ x else packet G f s (t f) 1 x σ

def major (β : ℝ) (f : E) (x : Sample m) := if f = e then bound β x * H x else bound β x

theorem unroll (s : ℝ) (σ : V → Spin N) (x : E → Sample m) :
    (∏ f, unrolled G e t L H s σ f (x f)) =
      (∏ f, packet G f s (t f) 1 (x f) σ) * (bump G e (t e) L (x e) σ * (H (x e) : ℂ)) := by
  have he : (∏ f ∈ univ.erase e, unrolled G e t L H s σ f (x f)) =
      ∏ f ∈ univ.erase e, packet G f s (t f) 1 (x f) σ := by
    exact prod_congr rfl fun f hf => ite_eq_right (ne_of_mem_erase hf)
  rw [← prod_erase_mul _ _ (mem_univ e), he,
    ← prod_erase_mul univ (fun f => packet G f s (t f) 1 (x f) σ) (mem_univ e)]
  rw [unrolled, ite_eq_left rfl, tagged, packet_bump]
  ring

variable [Fintype V]

def table (s : ℝ) (p : (V → Spin N) × (E → Sample m)) :=
  (Fill.spinWeight G p.1 : ℂ) * ∏ f, unrolled G e t L H s p.1 f (p.2 f)

theorem table_eq (s : ℝ) (p : (V → Spin N) × (E → Sample m)) :
    table G e t L H s p = (density G s (pack p) : ℂ) * test G e t L H (pack p) := by
  rw [table, unroll, density_pack, test, weight, boost_eq, extra_eq]
  have h (f : E) : packet G f s (t f) 1 (p.2 f) p.1 =
      (change G f s (p.2 f) p.1 : ℂ) * tilt G f (t f) (p.2 f) p.1 := by
    rw [packet_tilt, packet_zero]
  simp only [read_pack, h, prod_mul_distrib, Complex.ofReal_mul,
    Complex.ofReal_prod]
  change _ = _ * (((∏ i, tilt G i (t i) (p.2 i) p.1) * bump G e (t e) L (p.2 e) p.1) *
    (H (p.2 e) : ℂ))
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Window
end
