module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Row.Exchange

/-! The background consists of oriented short dipoles. Only a single two-center test is required when no third dipole is present. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Row

open MeasureTheory Dipole Bridge.Arm StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {u v x y : Site}
  {P : XY.Charge Site} {V : ι → ι → ℝ} {S T : Finset ι} {i j k : ι}
  {U B : ℝ}
variable {b a : ι → Site}

def background (b a : ι → Site) (S : Finset ι) : XY.Charge Site :=
  ∏ i ∈ S, evaluation (b i) / evaluation (a i)

omit [Fintype ι] in
theorem background_insert (hk : k ∉ S) :
    background b a (insert k S) = background b a S * evaluation (b k) / evaluation (a k) := by
  rw [background, Finset.prod_insert hk,mul_comm, mul_div_assoc,background]

def allowed (b a : ι → Site) (S : Finset ι) (i : ι) (u : Site) :=
  u = b i ∨ i ∉ S ∧ u = a i

def factor (U B : ℝ) (S : Finset ι) (i : ι) := if i ∈ S then B/U else 1

omit [Fintype ι] [DecidableEq ι] in
theorem allowed.mono (h : allowed b a T i x) (hs : S ⊆ T) : allowed b a S i x :=
  h.imp_right fun h => ⟨mt (fun h => hs h) h.1,h.2⟩

omit [Fintype ι] in
theorem factor_insert (U B : ℝ) (h : i ≠ k) :
    factor U B (insert k S) i = factor U B S i := by
  simp [factor,h]

omit [Fintype ι] in
theorem factor_nonneg (hU : 0 < U) (hB : 0 < B) (S : Finset ι) (i : ι) :
    0 ≤ factor U B S i := by unfold factor; split <;> positivity

structure Input (ν : ProbabilityMeasure (SpinConfiguration 2))
    (b a : ι → Site) (V : ι → ι → ℝ) (U B : ℝ) : Prop where
  free : IsFreeBoundaryState betaChi ν
  small : Small V
  ordinary : 0 < U
  charge : 0 < B
  diagonal : ∀ i, twoPoint ν (b i - a i) = U
  local_bound : ∀ i j, i ≠ j → ∀ S : Finset ι, S ⊆ {i,j} →
    ∀ x y, allowed b a S i x → allowed a b S j y →
    leg ν (background b a S) x y ≤
      U * factor U B S i * factor U B S j * V i j * corr ν (background b a S)

structure Controlled (ν : ProbabilityMeasure (SpinConfiguration 2))
    (b a : ι → Site) (V : ι → ι → ℝ) (U B : ℝ) (S : Finset ι) : Prop where
  pos : 0 < corr ν (background b a S)
  diagonal : ∀ i ∉ S,
    U * (1-paths V S i i) * corr ν (background b a S) ≤ leg ν (background b a S) (b i) (a i)
  cross : ∀ i j, i ≠ j → ∀ x y, allowed b a S i x → allowed a b S j y →
    leg ν (background b a S) x y ≤
      U * factor U B S i * factor U B S j * paths V S i j * corr ν (background b a S)

omit [DecidableEq ι] in
theorem Small.entry (h : Small V) (S : Finset ι) (i j : ι) : paths V S i j ≤ 1/8 :=
  (Finset.single_le_sum (fun b _ => h.paths_nonneg S i b) (Finset.mem_univ j)).trans
    (h.paths_sum S i)

theorem Controlled.half (h : Controlled ν b a V U B S)
    (e : Input ν b a V U B) (hi : i ∉ S) :
    U/2 * corr ν (background b a S) ≤ leg ν (background b a S) (b i) (a i) := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ h.pos.le) (h.diagonal i hi)
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (by linarith only [e.small.entry S i i]) e.ordinary.le

theorem Controlled.extend (h : Controlled ν b a V U B S)
    (e : Input ν b a V U B) (hi : i ∉ S) :
    0 < corr ν (background b a (insert i S)) := by
  rw [background_insert hi]
  exact (mul_pos (half_pos e.ordinary) h.pos).trans_le (h.half e hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Row
end
