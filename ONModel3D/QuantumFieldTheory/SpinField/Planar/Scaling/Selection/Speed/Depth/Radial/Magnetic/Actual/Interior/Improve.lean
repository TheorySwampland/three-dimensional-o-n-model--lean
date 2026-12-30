module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The full signed row inherits the small central bound on the
inner half of every window. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior

open Finset MeasureTheory Reference
open Meet.Reading (Hilbert positive project)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Interior (pairing Interval)
open UniqueCFT.Report (Law)
open scoped Classical
open Real (exp log)
open Reverse (normAt lift center predict Test)
open NonGaussian Filter Asymptotics
open Meet (PositiveScale depth)
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (History Readout offset offset_zero offset_room
  margin margin_pos growing charge_right shield depth_room Trends)

universe u

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m : ℕ} {U : Channel (width m) A}
    {σ : Type} {F : Filter σ} {K S : σ → ℕ} {q : σ → ℕ → Letters A}
    {V : σ → ℕ → ∀ r, Word A r → ℝ} {G : ∀ s, ℕ → Reverse.Row A (S s)} {y : σ → ℝ}
    {hh : ∀ s j, Homogeneous (q s j)}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {k L a₀ a R W : ℕ} {d κ ε η γ ω γ₀ T B : ℝ}

def Windows (F : Filter σ) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hc : Meet.Mixing.Interior U) (q : σ → ℕ → Letters A) (κ ε : ℝ) (L : ℕ) (K : σ → ℕ) : Prop :=
  ∀ᶠ s in F, ∀ j t : ℕ, j+t ≤ 2*K s →
    Interval ν hc κ ε L t 1 1 1 (fun i => q s (j+i)) (fun i => q s (j+i))

theorem improve (price : Price ν η L k ω γ₀)
    (hc : Meet.Mixing.Interior U) (hκ : 0 < κ) (hq : ∀ s j, Lower (q s j) κ)
    (ho : (0:Site) ∉ U.cell) (hm : 0 < m) (hε : ε ≤ η) (ha : 4 ≤ a)
    (hd : 0 < d) (hT : 0 < T) (hω : 0 < ω) (hγ : 0 ≤ γ) (hγ' : γ ≤ γ₀)
    (hy : PositiveScale F y) (hK : K = depth y R) (hR : 4 ≤ R) (hW : 8 ≤ 2*ω*W)
    (hR' : 2*(W+1) ≤ R) (he : ∀ᶠ s in F, exp (K s) ≤ 1+(S s:ℝ))
    (hwin : Windows F ν hc q κ ε L K)
    (hG : ∀ᶠ s in F, ∀ j ≤ 2*K s, Reverse.Cost (q s j) k a (y s)⁻¹ (G s j))
    (hdef : ∀ᶠ s in F, ∀ j < 2*K s, Reverse.Cost (q s j) k a (T*y s^((3:ℝ)/2))
      (defect hc hκ (hq s) (G s) (V s) j))
    (x : σ → ℝ) (hx : ∀ᶠ s in F, 0 ≤ x s) (hB : 0 < B)
    (hv : ∀ᶠ s in F, ∀ j t : ℕ, j+t ≤ 2*K s+1 →
      Feedback.Represented (q := fun i => q s (j+i)) (fun i => hh s (j+i)) k 27 d
        (y s^(-(a₀:ℝ))) t γ (B*exp (γ*((j:ℤ)-K s).natAbs)*(x s+y s^((3:ℝ)/2)))
        (fun i => V s (j+i))) :
    ∃ C > (0:ℝ), ∀ᶠ s in F, ∀ j : ℕ, 2*j ≤ 3*K s →
      Reverse.Cost (q s j) (2*k) (a+1)
        (C*exp (γ*((j:ℤ)-K s).natAbs)*(x s+y s^((3:ℝ)/2))) (G s j) := by
  obtain ⟨C,hC,H,hH,h⟩ := price d hd m a₀ a ha T hT (W+1) (by positivity)
  have ht : ∀ᶠ s in F, 2*depth y W s ≤ K s := by rw [hK]; exact separate hy hR'
  have hlarge : ∀ᶠ s in F, 4 ≤ K s := by
    rw [hK]
    exact (growing hy (show 0 < R by omega)).eventually (eventually_ge_atTop _)
  refine ⟨C*(B+1),by positivity,?_⟩
  filter_upwards [hy.pos,hy.zero.eventually_le_const one_pos,hy.upper_depth W,ht,hlarge,he,hwin,
    hG,hdef,hx,hv,terminal hy hω hW hT,support hy hK hR he hH]
    with s hy hy' htime ht hlarge he hwin hG hdef hx hv hter hsize j hj
  let t := depth y W s
  have hjt : j+t ≤ 2*K s := by unfold t; omega
  have hks : K s ≤ S s := by
    have := (Real.add_one_le_exp (K s)).trans he
    exact Nat.cast_le.mp (by linarith only [this] : (K s:ℝ) ≤ S s)
  have hex : exp t ≤ 1+(S s:ℝ) :=
    (Real.exp_le_exp.mpr (Nat.cast_le.mpr (show t ≤ K s by unfold t; omega))).trans he
  have hr := h hc hκ (hwin j t hjt) (fun i => hh s (j+i)) (fun i => V s (j+i))
    (fun i => G s (j+i)) ho hm hε hy hy' hγ' (by positivity) (by unfold t; omega)
    (by omega) hex htime hsize hter (hv j t (by omega)) (hG _ (by omega)) (hG _ hjt)
    (fun i hi => hdef _ (by omega))
  rw [add_zero] at hr
  refine hr.mono (by positivity) le_rfl le_rfl ?_
  let E := exp (γ*((j:ℤ)-K s).natAbs)
  let τ := y s^((3:ℝ)/2)
  have hτ : 0 ≤ τ := by unfold τ; positivity
  have h₁ : τ ≤ E*(x s+τ) := (le_add_of_nonneg_left hx).trans
    (le_mul_of_one_le_left (by positivity) (Real.one_le_exp (mul_nonneg hγ (Nat.cast_nonneg _))))
  linarith only [mul_le_mul_of_nonneg_left h₁ hC.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior
