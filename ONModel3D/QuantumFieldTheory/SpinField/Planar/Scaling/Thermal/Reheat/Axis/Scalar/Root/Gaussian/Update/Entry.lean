module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Weight
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Reading

/-! Each actual term of the randomly ordered two-grid update has
a uniform finite moment before the integration over grid marks.
The deterministic bound is only used for this integration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update

open Critical Filter MeasureTheory QFTInfra.Foundation StatisticalMechanics PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Nets

local notation "Ω" => SpinConfiguration 2

variable (N : Nets) (W : Grid.Window) (d : Length.Band)
    {ω : Sample} {i : Nets.Label} {S : Finset Nets.Label} {r : ℕ}

open Response.Root (Bounded affine)

def price (N : Nets) (W : Grid.Window) (p : ℕ) : ℝ :=
  3 * Grid.momentPrice (Nets.rate N.k W) (budget N.k W) (Nets.capacity N.k) p

theorem price_pos (p : ℕ) : 0 < price N W p :=
  mul_pos (by norm_num) (Grid.momentPrice_pos (Nets.rate_pos W _) (budget_one W _)
    (Nets.capacity_pos _) _)

private theorem absolute {ν : Grid.Law} {I : Type} [Fintype I] {T : Grid.Table I}
    {M L a B : ℝ} (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M) (c : Part)
    (hc : Bounded T M 4096 (affine (polarization c) T))
    (hS : ∀ u, Posterior.Controlled ν a B (T.signal u))
    (hV : ∀ i b j, Posterior.Controlled ν a B (T.velocity i b j))
    (hL : ∀ u σ, |T.signal u σ| ≤ L) (σ : Ω) :
    |Grid.root ν M c T σ| ≤ Grid.cost a B M I (L^12) := by
  have hh := report_bound ha hB hM (by norm_num) hc hS hV σ
  rw [Real.norm_eq_abs,div_self (by norm_num : (4096:ℝ) ≠ 0),one_mul] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (Grid.factor_nonneg ha hB hM I))
  refine (add_le_add le_rfl (Grid.twelfth_le (fun u => hL u σ))).trans ?_
  unfold Grid.dimension
  have hn := Grid.noiseMoment_nonneg
  linarith only [hn,show 0 ≤ L^12 by positivity,
    Nat.cast_nonneg (α := ℝ) (Fintype.card (I × Fin 2))]

theorem estimate_located (hc : N.Comparable) (c : Part) {p : ℕ} (hp : 1 ≤ p)
    (r : ℕ) (hs : S ⊆ N.cut ω i) (hi : i ∈ S) :
    let ν := XY.freeState d
    let T := N.located W ν ω i S hi r (N.point ω)
    Estimate d r p (N.fixedCost W ν r (N.depth i.1))
      (price N W p * N.depth i.1 ^ 24) (Grid.centered ν (Grid.root ν (N.depth i.1) c T)) := by
  intro ν T
  let M := N.depth i.1
  have hM := N.depth_one i.1
  have h₀ : T.pos T.root = 0 := by simp [T,located]
  have hw : Bounded T M 4096 (affine (polarization c) T) := fun n _ _ hin =>
    Chain.weight_bound n c hM (Response.Root.pos_bound h₀ hin)
  have he := N.channels hc hs
  obtain ⟨hr,hV⟩ := controls N W d hc hi r ω
  have hS := hr ν (Or.inl rfl)
  have ha := Nets.rate_pos W N.k
  have hB := budget_one W N.k
  have hb := absolute ha hB hM c hw hS hV (N.signal_bound W ν ω i S hi r)
  obtain ⟨hh,hdep⟩ := regularity N W ν hi r ω c
  have hI := hh.integrable_of_hasCompactSupport (μ := ν.toMeasure) (.of_compactSpace _)
  refine ⟨hh.sub continuous_const,fun _ _ e => congrArg (· - _) (hdep e),?_,?_,?_⟩
  · intro σ
    refine (abs_sub _ _).trans (le_trans ?_ (Nets.fixed_bound W hM he (N.signalCap W ν r)))
    rw [two_mul]
    exact add_le_add (hb σ) (abs_integral_le_integral_abs.trans
      ((integral_mono hI.abs (integrable_const _) hb).trans_eq
        (by rw [integral_const,probReal_univ,one_smul])))
  · simp only [Grid.centered]
    rw [integral_sub hI (integrable_const _),integral_const,probReal_univ,one_smul,sub_self]
  intro μ hμ
  have hl := Volume.centered_bound ha hB hM (by norm_num) hw hp he hS hV (hr μ hμ)
    hh.measurable
  exact hl.2.trans_eq (by unfold price; rw [div_self (by norm_num : (4096:ℝ) ≠ 0),mul_one])

theorem read_estimate (hc : N.Comparable) (c : Part) {p : ℕ} (hp : 1 ≤ p)
    (hr : 2*N.reach ≤ r) {M : ℝ} (hM : ∀ b, N.depth b ≤ M)
    (ha : N.anchor ω i ∈ box N.reach) (hs : S ⊆ N.cut ω i) :
    Estimate d r p (N.fixedCost W (XY.freeState d) r M) (price N W p * M^24)
      (N.read W (XY.freeState d) c ω i S) := by
  have hq := price_pos N W p
  by_cases hi : i ∈ S
  · rw [read_eq N W d c hr ha hs hi]
    have hm := pow_le_pow_left₀ (zero_le_one.trans (N.depth_one i.1)) (hM i.1) 24
    exact (estimate_located N W d hc c hp r hs hi).mono
      (mul_le_mul_of_nonneg_left hm (pointPrice_pos W _ _).le)
      (mul_le_mul_of_nonneg_left hm hq.le)
  rw [Nets.read,dite_eq_right hi]
  exact Estimate.zero (N.fixedCost_nonneg W _ _ _) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update
end
