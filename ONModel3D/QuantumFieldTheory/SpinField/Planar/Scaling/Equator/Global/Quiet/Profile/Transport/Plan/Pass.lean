module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Plan.Stage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pass from eventually valid physical stations to the exact exponential
inequality. The two error margins absorb all constants before choosing the
final depth threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward.Growth

open Filter Real Set
open scoped Topology

variable {M T f g : ℕ → ℝ} {x y z K p q r : ℝ}

open Critical NonGaussian MeasureTheory Stress.Fixed
open Window.Ramp.Budget.Plan.Scale (State)
open Insertion (expense Pricing)
variable {ν : State} {B : ℝ} {s : Scales} {c : Costs ν} {κ : Primitive.Control}
    {σ : ℝ} {D N : ℕ → ℝ}

open Insertion (Frame)
open Frame (Shell)
open Selection.Observation.Estimate.Discrete (Raw)
variable {Λ : Shell ν B κ} {Y : ℕ → Observable} {V : ℕ → Fin 3 → Observable}
    {U : ℕ → Raw} {J L A H C : ℝ}

open Rigid.Special.Final (Rates)
open Rigid.Special.Source (Room)
variable {δ δ₀ C₀ : ℝ} {a : Record ν B κ}

open Insertion (Edge Entries)
open Selection.Speed (spacing)
variable {F : Frame} {w j e u v : ℝ} {U₀ : Raw}
    {Y₀ : Observable} {V₀ : Fin 3 → Observable}
    {i : ℕ} {t ξ α : ℝ}

theorem Record.pass (a : Record ν B κ) (s : Scales) (h : a.Rates s)
    (ht : ∀ᶠ i in atTop, 16*s.b*s.deep i ≤ T i)
    {α ξ : ℕ → ℝ} (ha : Pay s.deep 0 α) (hx : ∀ᶠ i in atTop, ξ i ∈ Icc (0:ℝ) 1)
    (hw : ∀ᶠ i in atTop, Station a s i (T i) (α i) (ξ i) (Y i) (V i) (U i))
    (hC : 8 ≤ C) (j : ℝ) :
    ∀ᶠ i in atTop, Estimate (chart ν (T i) (s.small i) (Y i) (V i))
      (Rigid.Special.Source.Lattice.Window.shrink s.q s.b s.w j C (s.deep i))
      B (s.size i) (s.deep i) (1/s.size i) := by
  have hc : 0 < C := by linarith only [hC]
  filter_upwards [arrange s a.Λ hC,hw,Record.plain h ht Y V U ha hx,Record.marked h ht Y V U hc ha]
    with i hg hi h₁ h₂
  refine hi.conclusion hg h₁ h₂ _ ?_ ?_ ?_ rfl
  all_goals simp only [Rigid.Special.Source.Lattice.Window.shrink,Scales.hole,Scales.small,neg_mul]

def make (g : Gauge ν B) (c : Costs ν) (Λ : Shell ν B κ)
    (L K J A H p C T : ℝ) (k n m : ℕ) (Z fee polar exchange : ℝ) :
    Record ν B κ :=
  ⟨g,c,Λ,L,K,J,A,H,p,C,T,k,n,m,Z,max (1+8*B*(1+Λ.K)) (c.first L+(3+H)),
    fee,polar,exchange⟩

theorem max_fee (Λ : Shell ν B κ) (L U : ℝ) :
    ∃ f > (0:ℝ), uniformFee Λ f ∧ L ≤ 64^4*κ.cost*f ∧ U ≤ f := by
  obtain ⟨K,hK,h⟩ := uniform_fee Λ
  let f := max K (max (L/(64^4*κ.cost)) U)
  refine ⟨f,hK.trans_le (le_max_left ..),fun Y hy H hh => (h Y hy H hh).trans ?_,?_,
    (le_max_right ..).trans (le_max_right ..)⟩
  · exact mul_le_mul_of_nonneg_right (le_max_left ..) (zero_le_one.trans hy)
  have hc := κ.cost_pos
  exact (div_le_iff₀' (by positivity)).mp ((le_max_left ..).trans (le_max_right ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward.Growth
end
